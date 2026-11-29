#!/usr/bin/env python3
"""Independent checker for "Forests refute two problems on directed generalized coloring numbers".

Works directly from the definitions of Li, Nesetril and Yang (arXiv:2611.33681, Section 3) by enumerating
simple directed paths (not the iterated-expansion encoding used in Spec.lean). Exact, no floating point.
"""
import itertools, math, sys

def paths_from(y, out, k):
    """All simple directed paths starting at y with 1..k arcs, as vertex tuples."""
    res, stack = [], [(y,)]
    while stack:
        p = stack.pop()
        if len(p) > 1: res.append(p)
        if len(p) - 1 < k:
            for v in out[p[-1]]:
                if v not in p: stack.append(p + (v,))
    return res

def reach(n, out, pos, y, k, weak):
    s = {y}
    for p in paths_from(y, out, k):
        x = p[-1]
        if pos[x] >= pos[y]: continue
        if weak:
            if all(pos[z] >= pos[x] for z in p): s.add(x)
        else:
            if all(pos[z] > pos[y] for z in p[1:-1]): s.add(x)
    return s

def params(n, arcs, k):
    out = {v: [] for v in range(n)}; inn = {v: [] for v in range(n)}
    for u, v in arcs: out[u].append(v); inn[v].append(u)
    best = [math.inf] * 4
    for order in itertools.permutations(range(n)):
        pos = {v: i for i, v in enumerate(order)}
        m = [0, 0, 0, 0]
        for y in range(n):
            Sp, Wp = reach(n, out, pos, y, k, False), reach(n, out, pos, y, k, True)
            Sm, Wm = reach(n, inn, pos, y, k, False), reach(n, inn, pos, y, k, True)
            for i, val in enumerate((len(Sp), len(Wp), len(Sp | Sm), len(Wp | Wm))):
                m[i] = max(m[i], val)
        best = [min(a, b) for a, b in zip(best, m)]
    return best  # col+, wcol+, col, wcol of the orientation

def graph_params(n, edges, k):
    P = [params(n, [(u, v) if b >> i & 1 else (v, u) for i, (u, v) in enumerate(edges)], k)
         for b in range(1 << len(edges))]
    return P, max(p[2] for p in P), max(p[3] for p in P), max(p[0] for p in P), max(p[1] for p in P)

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg); ok &= cond

# Theorem 1 (Problem 3.6) for P4 and k = 2, 3.
P4 = [(0, 1), (1, 2), (2, 3)]
for k in (2, 3):
    P, col, wcol, colp, wcolp = graph_params(4, P4, k)
    check(col == 2 and wcol == 3, f"P4, k={k}: col_k(G)=2, wcol_k(G)=3")
    check(all(p[0] == 1 and p[1] == 1 for p in P), f"P4, k={k}: every orientation has col+=wcol+=1")
    check(not any(p[0] == math.ceil(col / 2) and p[1] == math.ceil(wcol / 2) for p in P),
          f"P4, k={k}: no orientation attains (ceil(col/2), ceil(wcol/2)) = (1, 2)")
# Theorem 2(i) (Problem 3.5, weak part).
check(wcol > 2 * wcolp, "P4, k=3: wcol_k(G) = 3 > 2 = 2*wcol+_k(G)")
# Theorem 2(ii): wcol of the directed path equals tree-depth for long paths (n = 7: td = 3, n = 8: td = 4).
for n, td in ((7, 3), (8, 4)):
    dirp = [(i, i + 1) for i in range(n - 1)]
    check(params(n, dirp, n)[3] == td, f"directed P{n}, k={n}: wcol = {td} = td(P{n})")
# Proposition 3 (k = 1) and the strong part for small graphs, k = 1, 2.
small = [(3, [(0,1),(1,2),(0,2)]), (4, [(0,1),(1,2),(2,3),(3,0)]), (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
         (5, [(0,1),(1,2),(2,3),(3,4),(4,0)]), (5, [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1)])]
for n, E in small:
    for k in (1, 2):
        P, col, wcol, colp, wcolp = graph_params(n, E, k)
        check(col <= 2 * colp, f"n={n}, |E|={len(E)}, k={k}: col_k(G)={col} <= 2*col+_k(G)={2*colp}")
# Sharpness (Remark 4): K5, k = 1.
K5 = list(itertools.combinations(range(5), 2))
P, col, wcol, colp, wcolp = graph_params(5, K5, 1)
check(col == 5 and colp == 3, "K5, k=1: col_1 = 5, col+_1 = 3 = (n+1)/2")
print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED"); sys.exit(0 if ok else 1)
