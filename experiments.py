"""Small exact experiments. Standalone Python 3.10+, no solver or network.
This program is not a proof input. Colours are interchangeable.
"""
from itertools import combinations, product
from collections import Counter
from random import Random


def make(n, es):
    edges = sorted(set(tuple(sorted(e)) for e in es))
    assert all(0 <= a < b < n for a, b in edges)
    neigh = [set() for _ in range(n)]
    for a, b in edges:
        neigh[a].add(b)
        neigh[b].add(a)
    index = {e: i for i, e in enumerate(edges)}
    def pos(a, b):
        return index[tuple(sorted((a, b)))]
    squares = []
    high = False
    fan = False
    four = False
    for x, z in combinations(range(n), 2):
        cn = neigh[x] & neigh[z]
        four |= len(cn) >= 4
        for y, w in combinations(sorted(cn), 2):
            if x < y:
                squares.append((pos(x, y), pos(z, w), pos(y, z), pos(w, x)))
                high |= all(len(neigh[t]) >= 3 for t in (x, z, y, w))
    for S in neigh:
        for b, c in combinations(S, 2):
            if b in neigh[c]:
                U, W = (neigh[b] & S) - {c}, (neigh[c] & S) - {b}
                fan |= bool(U and W and len(U | W) >= 2)
    loads = Counter(i for s in squares for i in s)
    return (edges, squares, [set(e) for e in edges], max(map(len, neigh)),
            max(loads.values(), default=0), not high, not fan, not four)


def colorable(classes, q):
    """Exact DSATUR recursion on the graph of intersections of supports."""
    n = len(classes)
    adj = [{j for j in range(n) if j != i and classes[i] & classes[j]}
           for i in range(n)]
    c = {}
    def extend(used):
        if len(c) == n:
            return True
        left = [i for i in range(n) if i not in c]
        forbidden = {i: {c[j] for j in adj[i] if j in c} for i in left}
        i = max(left, key=lambda v: (len(forbidden[v]), len(adj[v])))
        for k in range(min(q, used+1)):
            if k not in forbidden[i]:
                c[i] = k
                if extend(max(used, k+1)):
                    return True
                del c[i]
        return False
    return extend(0)


def test(data, q=None):
    """Select one repeated opposite pair per square, merging its classes."""
    E, Q, support, degree = data[:4]
    if q is not None and degree > q:
        return False
    def branch(j, owner, bags):
        while j < len(Q):
            a, b, u, v = (owner[i] for i in Q[j])
            j += 1
            if a == b or u == v:
                continue
            for i, k in ((a, b), (u, v)):
                if bags[i].isdisjoint(bags[k]):
                    new = bags.copy()
                    new[i] = new[i] | new[k]
                    new[k] = set()
                    if branch(j, [i if t == k else t for t in owner], new):
                        return True
            return False
        return q is None or colorable([b for b in bags if b], q)
    return branch(0, list(range(len(E))), support)


def threshold(g):
    if not test(g):
        return "infinite"
    return next(q for q in range(g[3], len(g[0])+1) if test(g, q))


def example(name, n, E):
    g = make(n, E)
    value = threshold(g)
    print(name, "n", n, "edges", len(g[0]), "squares", len(g[1]),
          "degree/load", g[3:5], "core-free/fan-free/no-four", g[5:], "p", value)
    return value


def compare():
    seven = set(product(range(3), range(3, 7))) - {(1, 6), (2, 5)}
    assert example("overlap", 7, seven) == "infinite"
    assert example("K2,4", 6, product(range(2), range(2, 6))) == "infinite"
    assert example("triangle plus a two-edge path per side", 6,
                   [(0,1),(1,2),(2,0),(0,3),(3,1),(1,4),(4,2),(2,5),(5,0)]) == 4
    # The published 15-vertex example, reconstructed by incidence.
    E = []
    for i in range(3):
        A, B = [3+2*i,4+2*i], [9+2*i,10+2*i]
        E.extend(product(A, B))
        E.extend((i, a) for a in A)
        E.extend(((i+1) % 3, b) for b in B)
    assert example("triangle of K3,3-e blocks", 15, E) == 6
    print("ordinary four-colour test on the 15-vertex example:", colorable(make(15,E)[2],4))


def check(data, c):
    E, Q, _, d, load, core, fanfree, no4 = data
    if d > 4:
        return
    ok = test(data)
    c["tested"] += 1
    c["forcing"] += not ok
    if core:
        assert ok == no4
        c["core"] += 1
        c["core_forcing"] += not ok
    if fanfree and load <= 2:
        assert ok
        c["thin"] += 1
    if ok:
        assert no4
    if not ok and no4:
        c["forcing_without_K24"] += 1


def samples():
    for n in range(4, 7):
        E = list(combinations(range(n), 2))
        counts = Counter()
        for i in range(1 << len(E)):
            check(make(n, [e for j, e in enumerate(E) if i >> j & 1]), counts)
        print("all labelled, n =", n, dict(sorted(counts.items())))
    rng = Random(7613)
    counts = Counter()
    for _ in range(10000):
        n = rng.randrange(7, 17)
        E = list(combinations(range(n), 2))
        rng.shuffle(E)
        d, graph = [0]*n, []
        for a, b in E:
            if d[a]<4 and d[b]<4 and rng.random() < 0.52:
                d[a] += 1
                d[b] += 1
                graph.append((a, b))
        check(make(n,graph), counts)
    print("mixed sample, seed 7613", dict(sorted(counts.items())))


if __name__ == "__main__":
    compare()
    samples()
