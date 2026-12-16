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


def rho(n):
    """One nontrivial factor of composite n, Pollard-Brent style."""
    y = 2 + n % 1000003
    c = 1 + (n // 1000003) % 1000003
    while True:
        g = 1
        r = 1
        q = 1
        ys = y
        x = y
        while g == 1:
            x = y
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
    cache = {}
    lines = []
    for token in data[1:]:
        x = int(token)
        ans = cache.get(x)
        if ans is None:
            ans = sigma(x)
            cache[x] = ans
        lines.append(str(ans))
    text = "\n".join(lines) + "\n"
    if out_path is None:
        sys.stdout.write(text)
    else:
        with open(out_path, "w") as fh:
            fh.write(text)


if __name__ == "__main__":
    main()
