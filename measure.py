"""Compute Figure 2 from integer counts. Run in the repository root."""
from collections import Counter, defaultdict
from csv import DictReader
from fractions import Fraction
from functools import lru_cache
from math import sqrt


def exact_gap(n, jobs):
    # Counts of mark words, aggregated by common shifts and dihedral symmetry.
    @lru_cache(None)
    def moves(x):
        counts = Counter()
        for i in range(n):
            hits = sum(2 * (x[i] < x[j]) + (x[i] == x[j])
                       for j in (i - 1, (i + 1) % n))
            if hits:
                y = x[:i] + (x[i] + 1,) + x[i+1:]
                if min(y):
                    y = tuple(v - 1 for v in y)
                key = min(z[j:] + z[:j] for z in (y, y[::-1]) for j in range(n))
                counts[key] += hits
        assert sum(counts.values()) == 2*n
        return tuple(counts.items())

    law = {(0,)*n: 1}
    for k in range(1, jobs+1):
        nxt = defaultdict(int)
        for x, count in law.items():
            for y, hits in moves(x):
                nxt[y] += count*hits
        law = nxt
        assert sum(law.values()) == (2*n)**k
    moves.cache_clear()
    return Fraction(sum(count*max(x) for x, count in law.items()), (2*n)**jobs)


def points():
    with open("measurements.csv", newline="") as source:
        rows = list(DictReader(source))
    assert [int(row["n"]) for row in rows] == [3,4,5,6,8,12,16,24,32,48,64,96,128,192,256]
    for row in rows:
        n, runs, total, squares = map(int, row.values())
        assert runs > 1 and 0 < total < runs*n**3 and total**2 < runs*squares
        mean = total / runs / sqrt(n)
        se = sqrt((runs*squares-total**2) / (n*runs**2*(runs-1)))
        if n <= 5:
            exact = exact_gap(n, n**3)
            value = float(exact) / sqrt(n)
            assert abs(mean-value) < 5*se
            yield f"% n={n}, exact mean gap = {exact}"
            yield rf"\exactpoint{{{n}}}{{{value:.8f}}}"
        yield rf"\samplepoint{{{n}}}{{{mean:.8f}}}{{{2*se:.8f}}}"


if __name__ == "__main__":
    print(*points(), sep="\n")
