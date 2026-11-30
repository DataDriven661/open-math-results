#!/usr/bin/env python3
"""Independent check of the Mandal-Mohan harmonic-mean result (no Lean, exact integers).

Checks
 1. Conjecture 1.19 directly: for 3 <= k <= KMAX and 1 <= n <= NMAX,
    n^k / sum_{i<=n} F_i^{-k} is an integer iff n in {1, 2}.
 1b. For k = 1, 2 and 1 <= n <= NMAX: integral iff n in {1, 2} or (k, n) = (2, 3).
 2. The valuation facts used in the proof, for 1 <= j <= JMAX:
    v2(F_j) = 0 (3 does not divide j), 1 (j = 3 mod 6), v2(j)+2 (6 | j);
    v3(F_j) = 0 (4 does not divide j), v3(j)+1 (4 | j).
 3. The two deficit identities for 6 <= n <= NDEF, 1 <= k <= KDEF, with S, L as in the paper:
    v2(S) = v2(L) - k(t+3) where 6*2^t <= n < 12*2^t,
    v3(S) = v3(L) - k(s+1) where 4*3^s <= n < 12*3^s.
 4. The small cases n = 3, 4, 5 in closed form, and the k = 2, n = 3 example (value 4).
Usage: python3 verify.py
"""
from fractions import Fraction
import sys

KMAX, NMAX, JMAX, NDEF, KDEF = 8, 500, 5000, 300, 6

def fibs(m):
    F = [0, 1]
    while len(F) <= m:
        F.append(F[-1] + F[-2])
    return F

F = fibs(max(NMAX, JMAX, NDEF) + 2)

def v(p, x):
    if p == 2:
        return (x & -x).bit_length() - 1
    c = 0
    while x % p == 0:
        x //= p; c += 1
    return c

ok = True
def check(cond, msg):
    global ok
    if not cond:
        ok = False
        print("FAIL:", msg)

# 1. the conjecture itself
for k in range(3, KMAX + 1):
    L, S = 1, 0                       # sum_{i<=n} F_i^-k = S / L exactly
    for n in range(1, NMAX + 1):
        f = F[n] ** k
        S, L = S * f + L, L * f
        integral = (n ** k * L) % S == 0  # n^k / (S/L) = n^k L / S
        check(integral == (n in (1, 2)), f"conjecture k={k} n={n}")
print(f"[1] conjecture: 3<=k<={KMAX}, 1<=n<={NMAX}: integral only at n=1,2", "OK" if ok else "")

# 1b. k = 1, 2 (Corollary 6): integral iff n in {1, 2}, or k = 2 and n = 3
for k in (1, 2):
    L, S = 1, 0
    for n in range(1, NMAX + 1):
        f = F[n] ** k
        S, L = S * f + L, L * f
        integral = (n ** k * L) % S == 0
        check(integral == (n in (1, 2) or (k, n) == (2, 3)), f"corollary k={k} n={n}")
print(f"[1b] k=1,2, 1<=n<={NMAX}: integral only at n=1,2 and (k,n)=(2,3)", "OK" if ok else "")

# 2. valuations of Fibonacci numbers
for j in range(1, JMAX + 1):
    e2 = 0 if j % 3 else (1 if j % 6 == 3 else v(2, j) + 2)
    e3 = 0 if j % 4 else v(3, j) + 1
    check(v(2, F[j]) == e2, f"v2(F_{j})")
    check(v(3, F[j]) == e3, f"v3(F_{j})")
print(f"[2] v2(F_j), v3(F_j) formulas for 1<=j<={JMAX}", "OK" if ok else "")

# 3. deficit identities
for k in range(1, KDEF + 1):
    L, S = 1, 0
    for n in range(1, NDEF + 1):
        f = F[n] ** k
        S, L = S * f + L, L * f
        if n < 6:
            continue
        t = max(t for t in range(0, 20) if 6 * 2 ** t <= n)
        s = max(s for s in range(0, 20) if 4 * 3 ** s <= n)
        check(n < 12 * 2 ** t and n < 12 * 3 ** s, "windows")
        check(v(2, S) == v(2, L) - k * (t + 3), f"2-adic deficit n={n} k={k}")
        check(v(3, S) == v(3, L) - k * (s + 1), f"3-adic deficit n={n} k={k}")
        check(2 ** (k * (t + 3)) * 3 ** (k * (s + 1)) > n ** k, f"size bound n={n} k={k}")
print(f"[3] deficit identities and size bound, 6<=n<={NDEF}, 1<=k<={KDEF}", "OK" if ok else "")

# 4. small cases
for k in range(1, 40):
    check(sum((F[1]*F[2]*F[3])**k // F[i]**k for i in (1, 2, 3)) == 2 ** (k + 1) + 1, "S(3,k)")
    check(sum((F[1]*F[2]*F[3]*F[4])**k // F[i]**k for i in (1, 2, 3, 4)) == 2 * 6**k + 3**k + 2**k, "S(4,k)")
    check(sum((F[1]*F[2]*F[3]*F[4]*F[5])**k // F[i]**k for i in range(1, 6)) == 2 * 30**k + 15**k + 10**k + 6**k, "S(5,k)")
check(Fraction(9) / (1 + 1 + Fraction(1, 4)) == 4, "k=2, n=3 example")
print("[4] closed forms for n=3,4,5 and the k=2, n=3 example", "OK" if ok else "")
print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
