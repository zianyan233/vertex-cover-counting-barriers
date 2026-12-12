"""Validate the new recurrences, prefix search, and obstruction."""
from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv
from time import perf_counter

from count import build_table, solve as old_count
from verify import expected
from wave2 import SMALL_ERRORS, active_sum, bip, correction, make_counter, solve


def bip_check(path):
    pairs = set()
    for line in Path(path).read_text().splitlines():
        a, b, x, y, *totals = map(int, line.split())
        assert len(totals) == a+b+1
        for k, value in enumerate(totals):
            assert value == bip(a, b, k, x, y) == bip(b, a, k, y, x), (a,b,k,x,y)
            pairs.update([(a,b,k,x,y), (b,a,k,y,x)])
    assert len(pairs) == sum((a+1)*(n-a+1)*(n+1) for n in range(11) for a in range(n+1))
    print(f"Passed {len(pairs)} bipartite entries on a+b <= 10, including both orientations.")


def counts_check(reference, active):
    ref = {0: [1]}
    for line in Path(reference).read_text().splitlines():
        method, n, *values = line.split()
        if method.startswith("seed"):
            continue
        n = int(n)
        row = list(map(int, values))
        assert row == expected(n)
        if method == "extension" or n == 1:
            ref[n] = row
    assert set(ref) == set(range(11))

    # Independent extension enumeration gives both the signed sums and
    # the number of graphs retained by the pruning rule.
    stats = {}
    for line in Path(active).read_text().splitlines():
        n,r,err,kept,nonzero = map(int,line.split())
        assert nonzero <= kept <= 1 << comb(n,2)
        stats[n,n-r] = err,kept,nonzero
        if n <= 7:
            assert active_sum(n,n-r,stats=True) == (err,kept,nonzero)
    assert set(stats) == {(n,n-r) for n in range(11) for r in range(3,n//2+1)}
    assert SMALL_ERRORS == {p:s[0] for p,s in stats.items() if p[0] < 2*p[1]}
    direct = make_counter(lambda n,k: stats[n,k][0])
    old = build_table(10,10)
    checked = 0
    for n in range(11):
        for k, value in enumerate(ref[n]):
            error = sum((-1)**x * comb(n,x) * old[n,k,x] for x in range(n+1))
            if (n,k) in stats:
                assert stats[n,k][0] == error
            if n == 2*k:
                assert error == correction(k)
            for x in range(n+1):
                assert direct(n,k,x) == solve(n,k,x) == old[n,k,x], (n,k,x)
            assert direct(n,k) == old_count(n,k) == value, (n,k,value)
            checked += 1
    print(f"Passed {checked} scalar entries on 0 <= k <= n <= 10, and all prefix counts.")
    print("n r signed_sum retained nonzero")
    print(Path(active).read_text().strip())

    # Independent check of the diagonal correction at 12 using the Wave 1
    # clique-number data through 12 for the missing strict interior value at 11.
    # The diagonal count itself is never supplied to the recurrence.
    def known_error(n,k):
        if n<=10:
            return stats[n,k][0]
        assert (n,k)==(11,6)
        return expected(n)[k]+sum((-1)**x*comb(n,x)*from11(n,k,x) for x in range(1,n+1))
    from11 = make_counter(known_error)
    assert from11(12,6) == expected(12)[6]
    print(f"With f(11,6) supplied, f(12,6) = {from11(12,6)} passed.")

    for n in [20,24,40]:
        bip.cache_clear()
        correction.cache_clear()
        start = perf_counter()
        d = correction(n//2)
        elapsed = perf_counter()-start
        print(f"Correction at n={n} in {elapsed:.4f}s, {len(str(abs(d)))} digits, D={d}")
    for n in [20,24,40]:
        cold = make_counter(lambda m,b: stats[m,b][0])
        start = perf_counter()
        f = cold(n,5)
        elapsed = perf_counter()-start
        assert f == old_count(n,5)
        print(f"f({n},5) = {f} in {elapsed:.4f}s agrees with Wave 1.")


def slots_check():
    for n in range(5,11):
        for r in range(2,(n-1)//2+1):
            a = set(range(r))
            b = set(range(r,2*r))
            slot = list(range(r))*2 + [1+i%(r-1) for i in range(n-2*r)]
            forced, allowed = set(), set()
            for v,w in combinations(range(n),2):
                if {v,w} <= a or {v,w} <= b:
                    continue
                allowed.add((v,w))
                if slot[v] == slot[w] or {0,r} & {v,w}:
                    forced.add((v,w))
            assert forced <= allowed
            # Every completion contains the forced edges. Adding edges
            # shrinks the independent family and enlarges neighborhoods.
            for graph in (forced,allowed):
                nbr = [0]*n
                for v,w in graph:
                    nbr[v] |= 1 << w
                    nbr[w] |= 1 << v
                large = []
                for s in range(1,1<<n):
                    t = 0
                    for v in range(n):
                        if s & (1 << v):
                            t |= nbr[v]
                    if s & t:
                        continue
                    assert t.bit_count() > s.bit_count()
                    if s.bit_count() >= r:
                        large.append(s)
                assert large == [(1<<r)-1, ((1<<r)-1)<<r]
    print("Passed all strict slot constructions through n=10.")


if __name__=="__main__":
    bip_check(argv[3])
    counts_check(argv[1],argv[2])
    slots_check()
