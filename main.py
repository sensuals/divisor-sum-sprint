import os
import sys
from math import cbrt, gcd, isqrt


def _small_primes(limit):
    sieve = bytearray(b"\x01") * limit
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:limit:step] = b"\x00" * ((limit - 1 - start) // step + 1)
    return [i for i in range(limit) if sieve[i]]


SMALL = _small_primes(1000)
PRIMORIAL = 1
for _p in SMALL:
    PRIMORIAL *= _p

# Deterministic Miller-Rabin bases: the seven-base set decides every
# integer below 2**64; smaller ranges need fewer bases.
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    if n < 3215031751:
        bases = (2, 3, 5, 7)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    else:
        bases = BASES
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n, budget=None):
    """One nontrivial factor of composite n, Pollard-Brent style.

    With a budget, give up (return None) once the step count passes it,
    so a batch method can take over the hard cases.
    """
    y = 2 + n % 1000003
    c = 1 + (n // 1000003) % 1000003
    steps = 0
    while True:
        g = 1
        r = 1
        q = 1
        ys = y
        x = y
        while g == 1:
            if budget is not None and steps > budget:
                return None
            x = y
            steps += 2 * r
            for _ in range(r >> 3):
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
            for _ in range(r & 7):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                m = 128 if r - k > 128 else r - k
                for _ in range(m >> 3):
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    q %= n
                for _ in range(m & 7):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if g != n:
            return g
        c += 1
        y += 1


def crt_anchor(ns, budget, c=1):
    """Pollard walks for several moduli at once, packed by CRT.

    One walk modulo prod(ns) is, residue by residue, a walk modulo
    each n, so a single big-integer iteration advances every walk.
    Anchor blocks double in length; a batched gcd against each n
    spots the collisions. Returns {index: factor} for those found
    within the step budget. The modulus is rebuilt without the
    finished members after each block, so it shrinks as they drop.
    """
    found = {}
    active = list(range(len(ns)))
    y = 2
    steps = 0
    r = 128
    while active and steps < budget:
        N = 1
        for i in active:
            N *= ns[i]
        y %= N
        x = y
        q = 1
        k = 0
        while k < r and active and steps < budget:
            ys = y
            m = 128 if r - k > 128 else r - k
            for _ in range(m >> 3):
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                q %= N
            for _ in range(m & 7):
                y = (y * y + c) % N
                q = q * (x - y) % N
            steps += m
            for i in list(active):
                n = ns[i]
                g = gcd(q % n, n)
                if g > 1:
                    if g == n:
                        # Backtrack this one alone to the exact step;
                        # a full-cycle collision leaves g == n and the
                        # caller retries it another way.
                        xi = x % n
                        yi = ys % n
                        g = 1
                        guard = 0
                        while g == 1 and guard < 100000:
                            yi = (yi * yi + c) % n
                            g = gcd(xi - yi, n)
                            guard += 1
                    if 1 < g < n:
                        found[i] = g
                    active.remove(i)
            k += m
        r <<= 1
    return found


_P1_EXPONENT = None


def _p1_exponent():
    """lcm(1..5000) as a product of prime powers, built once."""
    global _P1_EXPONENT
    if _P1_EXPONENT is None:
        bound = 5000
        parts = []
        for p in _small_primes(bound):
            q = p
            while q * p <= bound:
                q *= p
            parts.append(q)
        while len(parts) > 1:
            nxt = []
            for i in range(0, len(parts) - 1, 2):
                nxt.append(parts[i] * parts[i + 1])
            if len(parts) % 2:
                nxt.append(parts[-1])
            parts = nxt
        _P1_EXPONENT = parts[0]
    return _P1_EXPONENT


def p_minus_1(ns):
    """Batch Pollard p-1 stage 1: one pow modulo prod(ns)."""
    N = 1
    for n in ns:
        N *= n
    a = pow(2, _p1_exponent(), N) - 1
    found = {}
    for i, n in enumerate(ns):
        g = gcd(a % n, n)
        if 1 < g < n:
            found[i] = g
    return found


def sigma(n):
    factors = {}
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        g = gcd(m, PRIMORIAL)
        if g > 1:
            for p in SMALL:
                if g % p == 0:
                    e = 0
                    while m % p == 0:
                        m //= p
                        e += 1
                    factors[p] = factors.get(p, 0) + e
                    if m == 1:
                        break
            if m == 1:
                continue
        # Any composite left has both factors at least 1000.
        if m < 1000000:
            factors[m] = factors.get(m, 0) + 1
            continue
        r = isqrt(m)
        if r * r == m:
            stack.append(r)
            stack.append(r)
            continue
        r = round(cbrt(m))
        if r * r * r == m:
            stack.append(r)
            stack.append(r)
            stack.append(r)
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        d = rho(m)
        stack.append(d)
        stack.append(m // d)
    total = 1
    for p, e in factors.items():
        total *= (p ** (e + 1) - 1) // (p - 1)
    return total


def solve_all(xs):
    """Divisor sums for a whole test case, factoring in batches.

    Easy parts (small primes, squares, cubes, primes) are stripped
    per number. Hard composite remainders first get a short solo
    Brent run; the large survivors are split by CRT-packed walks, a
    batch Pollard p-1, and a second packed walk with another
    constant, with solo Brent as the fallback for anything left.
    """
    uniq = list(dict.fromkeys(xs))
    factors = {x: {} for x in uniq}
    stack = [(x, x) for x in uniq]
    while stack:
        hard = []
        while stack:
            x, m = stack.pop()
            if m == 1:
                continue
            g = gcd(m, PRIMORIAL)
            if g > 1:
                for p in SMALL:
                    if g % p == 0:
                        e = 0
                        while m % p == 0:
                            m //= p
                            e += 1
                        factors[x][p] = factors[x].get(p, 0) + e
                        if m == 1:
                            break
                if m == 1:
                    continue
            if m < 1000000:
                factors[x][m] = factors[x].get(m, 0) + 1
                continue
            r = isqrt(m)
            if r * r == m:
                stack.append((x, r))
                stack.append((x, r))
                continue
            r = round(cbrt(m))
            if r * r * r == m:
                stack.append((x, r))
                stack.append((x, r))
                stack.append((x, r))
                continue
            if is_prime(m):
                factors[x][m] = factors[x].get(m, 0) + 1
                continue
            hard.append((x, m))
        if not hard:
            break
        survivors = []
        for x, m in hard:
            d = rho(m, budget=512)
            if d:
                stack.append((x, d))
                stack.append((x, m // d))
            else:
                survivors.append((x, m))
        big = [(x, m) for x, m in survivors if m.bit_length() >= 48]
        still = [(x, m) for x, m in survivors if m.bit_length() < 48]
        if len(big) < 3:
            still += big
            big = []
        mid = []
        for s in range(0, len(big), 4):
            grp = big[s:s + 4]
            found = crt_anchor([m for _, m in grp], 3072) if len(grp) > 1 else {}
            for i, (x, m) in enumerate(grp):
                if i in found:
                    d = found[i]
                    stack.append((x, d))
                    stack.append((x, m // d))
                else:
                    mid.append((x, m))
        rest = []
        for s in range(0, len(mid), 4):
            grp = mid[s:s + 4]
            found = p_minus_1([m for _, m in grp])
            for i, (x, m) in enumerate(grp):
                if i in found:
                    d = found[i]
                    stack.append((x, d))
                    stack.append((x, m // d))
                else:
                    rest.append((x, m))
        for s in range(0, len(rest), 4):
            grp = rest[s:s + 4]
            found = crt_anchor([m for _, m in grp], 1 << 22, c=7) if len(grp) > 1 else {}
            for i, (x, m) in enumerate(grp):
                if i in found:
                    d = found[i]
                    stack.append((x, d))
                    stack.append((x, m // d))
                else:
                    still.append((x, m))
        for x, m in still:
            d = rho(m)
            stack.append((x, d))
            stack.append((x, m // d))
    out = {}
    for x in uniq:
        total = 1
        for p, e in factors[x].items():
            total *= (p ** (e + 1) - 1) // (p - 1)
        out[x] = total
    return [out[x] for x in xs]


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    if os.path.isdir(in_dir):
        name = os.listdir(in_dir)[0]
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read().split()
        out_path = os.path.join(out_dir, name.rsplit(".", 1)[0] + ".out")
    else:
        data = sys.stdin.buffer.read().split()
        out_path = None
    xs = [int(token) for token in data[1:]]
    lines = [str(ans) for ans in solve_all(xs)]
    text = "\n".join(lines) + "\n"
    if out_path is None:
        sys.stdout.write(text)
    else:
        with open(out_path, "w") as fh:
            fh.write(text)


if __name__ == "__main__":
    main()
