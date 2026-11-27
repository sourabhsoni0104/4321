# verify_4321_4231.py  --  pip install numpy
import itertools, math
import numpy as np

OEIS = [1, 1, 2, 4, 8, 18, 38, 87, 192, 440, 998, 2290, 5272, 12136, 28150,
        65062, 151474, 351442, 819786, 1908065, 4456038, 10396496, 24300848,
        56795386, 132852610, 310877688, 727668738, 1704196516, 3991328120,
        9353198388, 21916754100, 51381073707, 120448701730]

# 1) Brute force straight from the definition (involutions avoiding 4321, 4231)
def brute(nmax):
    bad = {(3, 2, 1, 0), (3, 1, 2, 0)}
    out = []
    for n in range(nmax + 1):
        c = 0
        for p in itertools.permutations(range(n)):
            if any(p[p[i]] != i for i in range(n)):
                continue
            ok = True
            for idx in itertools.combinations(range(n), 4):
                v = [p[i] for i in idx]
                sv = sorted(v)
                if tuple(sv.index(t) for t in v) in bad:
                    ok = False
                    break
            c += ok
        out.append(c)
    return out

# 2) Motzkin paths with the paper's admissibility condition (Def. 8.2)
def paths(nmax):
    cur, out = {(0, 0): 1}, []          # state: (height, downs still needed before next H)
    for n in range(nmax + 1):
        out.append(sum(v for (h, r), v in cur.items() if h == 0))
        nxt = {}
        for (h, r), v in cur.items():
            moves = [(h + 1, r)]                              # U
            if h > 0: moves.append((h - 1, max(r - 1, 0)))    # D
            if r == 0: moves.append((h, h))                   # H
            for m in moves: nxt[m] = nxt.get(m, 0) + v
        cur = nxt
    return out

# 3) Exact power series of the continued fraction (Corollary 8.19)
def cf_series(N=33, K=12):
    one = [1] + [0] * (N - 1)
    def mul(a, b):
        c = [0] * N
        for i, ai in enumerate(a):
            if ai:
                for j in range(N - i): c[i + j] += ai * b[j]
        return c
    def inv(a):
        assert a[0] == 1
        b = one[:]
        for n in range(1, N):
            b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1))
        return b
    add = lambda a, b: [u + v for u, v in zip(a, b)]
    neg = lambda a: [-u for u in a]
    s = [0] * N
    for k in range(N):
        if 2 * k + 1 < N: s[2 * k + 1] = math.comb(2 * k, k) // (k + 1)
    q = mul(s, s)
    def qp(n):
        r = one
        for _ in range(n): r = mul(r, q)
        return r
    omq, s2 = add(one, neg(q)), mul(s, s)
    B = lambda n: add(mul(omq, omq), neg(mul(mul(s, qp(n)), add(one, q))))
    P = B(K)
    for n in range(K - 1, 0, -1):
        P = add(B(n), neg(mul(mul(s2, qp(2 * n + 2)), inv(P))))
    den = add(add(omq, neg(s)), neg(mul(mul(s2, qp(2)), inv(P))))
    return mul(add(one, neg(mul(q, q))), inv(den))

# Numerical side: H(s) = F(x(s)), x = s/(1+s^2), via the tridiagonal matrix
L = 6000
def H(s):
    q = s * s
    R = (1 - q) ** 2 - s * (1 + q) * q ** L
    for j in range(L - 1, 0, -1):
        R = (1 - q) ** 2 - s * (1 + q) * q ** j - (s * q ** (j + 1)) ** 2 / R
    return (1 - q * q) / (1 - q - s - (s * q) ** 2 / R)

def neg_count(s):
    """# negative eigenvalues of the truncated matrix (Sylvester: # negative LDL^T pivots)."""
    s = np.atleast_1d(np.asarray(s, float)); q = s * s
    d = 1 - q - s; cnt = (d < 0).astype(int); qj = q.copy()
    for i in range(1, L):
        d = (1 - q) ** 2 - s * (1 + q) * qj - (s * qj) ** 2 / d
        cnt += d < 0; qj = qj * q
    return cnt

def nc(s):
    q = s * s; d = 1 - q - s; c = int(d < 0); qj = q
    for i in range(1, L):
        d = (1 - q) ** 2 - s * (1 + q) * qj - (s * qj) ** 2 / d
        c += d < 0; qj *= q
    return c

if __name__ == "__main__":
    bf, pc, cf = brute(10), paths(200), cf_series()
    print("1) brute force n<=10 matches OEIS :", bf == OEIS[:11])
    print("2) path count  n<=32 matches OEIS :", pc[:33] == OEIS)
    print("3) contin. fraction  matches OEIS :", cf == OEIS)

    x0 = 0.3; s0 = (1 - math.sqrt(1 - 4 * x0 * x0)) / (2 * x0)
    print("4) F(0.3): series =", sum(c * x0 ** n for n, c in enumerate(pc)), " matrix =", H(s0))

    grid = 1 - np.geomspace(0.99, 0.005, 4000)        # s from 0.01 to 0.995, dense near 1
    cnt = neg_count(grid); poles = []
    for i in range(len(grid) - 1):
        if cnt[i] != cnt[i + 1]:
            lo, hi, c0 = grid[i], grid[i + 1], cnt[i]
            for _ in range(50):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if nc(mid) == c0 else (lo, mid)
            poles.append(((lo + hi) / 2, int(cnt[i + 1] - cnt[i])))
    print("5) poles of F (jump = change in # negative eigenvalues):")
    for k, (sp, jump) in enumerate(poles, 1):
        x = sp / (1 + sp * sp)
        print(f"   {k:2d}  x={x:.6f}  1/x={1/x:.5f}  jump={jump:+d}  "
              f"H(s-1e-6)={H(sp-1e-6):+.1e}  H(s+1e-6)={H(sp+1e-6):+.1e}")
    print("   Guttmann's estimates (OEIS): 1/x1 ~ 2.34824, 1/x2 ~ 2.1484")
    print("6) # negative eigenvalues:", [(s, nc(s)) for s in (0.5, 0.9, 0.95, 0.98, 0.99, 0.995)])