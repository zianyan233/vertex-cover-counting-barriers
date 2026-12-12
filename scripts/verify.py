"""Check counts, the exact failure threshold, and tiny instances of the grid obstruction."""
import sys
from itertools import combinations, accumulate
from math import comb
from count import SMALL, boundary, build_table, solve

# Clique numbers in increasing order from https://oeis.org/A395684/b395684.txt
cliques = [
    [], [1], [1,1], [1,6,1], [1,40,22,1], [1,387,570,65,1],
    [1,5788,21837,4970,171,1], [1,133500,1353096,576247,33887,420,1],
    [1,4682269,142458868,110940707,10151470,201152,988,1],
    [1,246348114,26197715153,37047560253,5082607533,144146058,1097364,2259,1],
    [1,19213627144,8510009449094,22009790890799,4471877959977,171670223007,
     1804264974,5668770,5065,1],
    [1,2198376297963,4882896977168198,23665388212672981,7114738026462962,
     358663904401506,4890635043459,20858688114,28217585,11198,1],
    [1,365587270414696,4920097329877798121,46652852370775249548,
     20833061985462604206,1357355901133017131,23117330793312426,
     125560747572909,228641421239,136791688,24498,1],
]


def expected(n):
    return list(accumulate(reversed(cliques[n]))) + [1 << comb(n, 2)]


def check_counts(path):
    rows = {}
    with open(path, encoding="ascii") as stream:
        for line in stream:
            method, n, *values = line.split()
            n = int(n)
            if not method.startswith("seed"):
                assert list(map(int, values)) == expected(n), line
            rows[method, n] = list(map(int, values))
    for (n, k), value in SMALL.items():
        assert n <= 2*k and value == rows["extension", n][k]
    table = build_table(7, 7, bases=None)
    for n in range(1, 8):
        for x in range(1, n+1):
            assert rows["seed"+str(x), n] == [table[n, k, x] for k in range(n+1)]
    for n in range(1, 13):
        for k, value in enumerate(expected(n)):
            if n <= 7:
                assert value == rows["exhaustive", n][k]
            if n <= 10 or k <= 5:
                assert build_table(n, k)[n, k, 0] == solve(n, k) == value, (n, k)
            if k in {0, 1, 2, n-2, n-1, n}:
                assert boundary(n, k) == value, (n, k)
    for n in [13, 20, 31, 48, 80]:
        for k in range(3):
            assert build_table(n, k)[n, k, 0] == boundary(n, k)
    print("Counts passed. Exhaustive through 7, independent extensions through 10, "
          "recurrence from smaller bases for k <= 5 through 12.")


def check_obstruction():
    for n in range(4, 13):
        for r in range(2, n//2+1):
            universe = set(range(n))
            a, b = set(range(r)), set(range(r, 2*r))
            def tests(use_a, use_b):
                edges = [set(e) for e in combinations(universe, 2)
                         if not ((use_a and set(e) <= a) or (use_b and set(e) <= b))]
                return {frozenset(x) for y in combinations(universe, r)
                        if all(not e.issubset(y) for e in edges)
                        for t in range(r+1) for x in combinations(y, t)}
            empty, left, right, both = [tests(i & 1, i & 2) for i in range(4)]
            assert not empty and left | right == both and left & right == {frozenset()}


def check_grid():
    for m in (2, 3, 4):
        grid = range(m*m)
        for mask in (range(1 << len(grid)) if m < 4 else [255]):
            if 5*mask.bit_count()*(m*m-mask.bit_count()) < m**4:
                continue
            best = []
            for swap in (False, True):
                for t in range(m):
                    pairs = []
                    for z in grid:
                        i, j = divmod(z, m)
                        w = (i*m+(t-j)%m) if swap else ((t-i)%m*m+j)
                        if (mask >> z) & 1 and not ((mask >> w) & 1):
                            pairs.append((z, w))
                    if len(pairs) > len(best):
                        best, orient, axis = pairs, swap, t
            assert 10*len(best) >= m*m
            if m == 4:
                assert len(best) == 8
            for x in range(1 << len(best)):
                for y in range(1 << len(best)):
                    # Construct the actual complement graph and look for a triangle.
                    edges = set()
                    for i in range(m):
                        j = (axis-i) % m
                        if i < j:
                            offset = m if orient else 0
                            edges.add((i+offset, j+offset))
                    for b, (u, v) in enumerate(best):
                        for cell, on in ((u, (x >> b) & 1), (v, not ((y >> b) & 1))):
                            if on:
                                edges.add((cell//m, m + cell % m))
                    tri = any(all(e in edges for e in combinations(triple, 2))
                              for triple in combinations(range(2*m), 3))
                    assert tri == bool(x & ~y)
    print("Four-graph obstruction and all small balanced grid partitions passed.")


if __name__ == "__main__":
    check_counts(sys.argv[1])
    check_obstruction()
    check_grid()
