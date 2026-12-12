"""Exact labeled graph counts. The general base case is still exponential in k²."""
from functools import cache
from itertools import combinations
from math import comb


# Fixed base values computed by verify_graphs.cpp, checked on every ./verify.sh run.
# Only entries at or below the cutoff m = 2b are stored.
SMALL = {
    (8, 4): 121294318, (8, 5): 263753186,
    (9, 5): 42275413468, (9, 6): 68473128621,
    (10, 5): 4645358121794, (10, 6): 26655149012593, (10, 7): 35165158461687,
}


@cache
def direct(n, k):
    """Enumerate graphs. Bit i tracks whether candidate cover i still works."""
    if k >= n - 1:
        return 1 << comb(n, 2)
    if k == n - 2:
        return (1 << comb(n, 2)) - 1
    covers = list(map(set, combinations(range(n), k)))
    hits = [sum(1 << i for i, c in enumerate(covers) if a in c or b in c)
            for a, b in combinations(range(n), 2)]

    def visit(pos, possible):
        if not possible or pos == len(hits):
            return int(bool(possible))
        return visit(pos + 1, possible) + visit(pos + 1, possible & hits[pos])

    # Avoid a recursion limit on larger instances.
    if len(hits) < 500:
        return visit(0, (1 << len(covers)) - 1)
    total = 0
    for g in range(1 << len(hits)):
        possible = (1 << len(covers)) - 1
        while g and possible:
            possible &= hits[g.bit_length() - 1]
            g ^= 1 << (g.bit_length() - 1)
        total += bool(possible)
    return total


def build_table(n, k, bases=SMALL):
    """Supply an optional cache of exact base counts indexed by (n,k)."""
    if not 0 <= k <= n:
        raise ValueError("Expected 0 <= k <= n")
    table = {}
    for m in range(n + 1):
        for b in range(min(k, m) + 1):
            for x in range(1, m + 1):
                w = m - 1
                table[m, b, x] = sum(
                    comb(m-x, j) * (1 << (comb(w, 2) - comb(w-j, 2)))
                    * table[w-j, min(b-j, w-j), x-1]
                    for j in range(min(b, m-x) + 1))
            if m > 2*b:
                result = sum((-1)**(x+1) * comb(m, x) * table[m, b, x]
                             for x in range(1, m+1))
            elif bases is not None and (m, b) in bases:
                result = bases[m, b]
            else:
                result = direct(m, b)
            table[m, b, 0] = result
    return table


def solve(n, k):
    if not 0 <= k <= n:
        raise ValueError("Expected 0 <= k <= n")
    if k <= 2 or k >= n-2:
        return boundary(n, k)
    return build_table(n, k)[n, k, 0]


def boundary(n, k):
    """Closed forms for k <= 2 and k >= n-2."""
    if k == 0:
        return 1
    if k >= n-1:
        return 1 << comb(n, 2)
    if k == n-2:
        return (1 << comb(n, 2)) - 1
    a = 1 << (n-1)
    if k == 1:
        return 1 + n*(a-1) - comb(n, 2)
    if k == 2:
        b = 1 << (2*n-3)
        return (1 + n*(a-1) + comb(n, 2)*(b-2*a+1)
                + comb(n, 3)*(7-3*a))
    raise ValueError("No boundary formula")


if __name__ == "__main__":
    import sys
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(solve(int(sys.argv[1]), int(sys.argv[2])))
