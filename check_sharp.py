"""Exact arithmetic regressions for the sharp proof. No external packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from verify import add, choices, evolve, gap, identity, slopes


def quotient_moments(n):
    # A separate enumeration by edges. Recenter and rotate the profile after
    # every step, so the gap is the largest coordinate of the representative.
    law = {(0,) * n: F(1)}
    for k in range(1, 11):
        nxt = Counter()
        for x, mass in law.items():
            for i in range(n):
                j = (i + 1) % n
                winners = [v for v in (i, j) if x[v] == min(x[i], x[j])]
                for v in winners:
                    y = list(x)
                    y[v] += 1
                    floor = min(y)
                    z = tuple(a - floor for a in y)
                    rep = min(z[r:] + z[:r] for r in range(n))
                    nxt[rep] += mass / (n * len(winners))
        law = nxt
        assert sum(law.values()) == 1
        assert all(sum(x) % n == k % n for x in law)
    return tuple(sum(mass * max(x)**p for x, mass in law.items()) for p in (1, 2))


def moments():
    # Form rates independently by looking at the two incident edges.
    # Counts are numbers of sequences of equally likely marks.
    for n in range(3, 7):
        states = Counter({(0,) * n: 1})
        for _ in range(10):
            nxt = Counter()
            for x, count in states.items():
                for i in range(n):
                    rate = sum(2 * (x[i] < x[j]) + (x[i] == x[j])
                               for j in (i - 1, (i + 1) % n))
                    assert rate == choices(x).count(i)
                    if rate:
                        nxt[add(x, i)] += count * rate
            states = nxt
        total = (2 * n) ** 10
        assert sum(states.values()) == total
        first, second = (F(sum(gap(x) ** p * c for x, c in states.items()), total)
                         for p in (1, 2))
        assert (first, second) == quotient_moments(n)
        assert first ** 2 <= second
        print(f"n={n}, 10 jobs, E[G]={first}, E[G^2]={second}")


def valley():
    # The oriented test at edge zero covers every rotation in the enumeration.
    # Compute 2*q^2 times the drift inequality with c=1/q.
    count = strict = clipped = charged = active = 0
    for n in range(3, 6):
        for x in product((-3, 0, 3, 11, 29), repeat=n):
            updates = [add(x, i) for i in choices(x)]
            for d in range(1, n):
                for sign in (1, -1):
                    def read(y):
                        g = slopes(y)
                        return (min(sign * g[0], -sign * g[d]),
                                sign * (d * y[0] - sum(y[1:d+1])))
                    z, a = read(x)
                    after = list(map(read, updates))
                    if z > 0:
                        strict += 1
                        assert sum(v - a for _, v in after) <= -2
                    for K, q in product((2, 3), (d, 16 * d)):
                        def potential(t, v):
                            return max(0, q * (t - 2 * K) + min(v, K * q)) ** 2
                        drift = sum(potential(*y) for y in after) - 2 * n * potential(z, a)
                        assert drift + 2 * K * q * (z > 4 * K) <= (
                            32 * q * q * (2 * z > K) + 2 * K * q * (abs(a) >= K * q))
                        count += 1
                        clipped += a >= K * q
                        active += potential(z, a) > 0
                        charged += z > 4 * K and abs(a) < K * q
    assert min(clipped, active, charged) > 0
    print(f"Valley drift {count}, strict pairs {strict}, active {active}, "
          f"upper clip {clipped}, charged away from clip {charged}")


def caps():
    # Use the Lean constants, including the tiny gain. Probe both sides of
    # every kink, with both children saturated and with one far above the cap.
    beta, jump = F(1, 10**49), 2**36
    count = missed = saturated = 0
    for K, m in product((F(1, 3), F(10**140)), (0, 1, 7, 37, 74)):
        B = 2**m * K
        cuts = (K / jump, K, B, K + B, 2 * B, 10**50 * B)
        grid = {F(0)} | {c + i * beta * K for c in cuts for i in (-1, 0, 1)}
        levels = [2**i * K for i in range(m + 1)]
        for x in grid:
            line = beta * min(x, B)
            for y in grid | {line / 2, line, 2 * line}:
                def reward(t):
                    return min(max(t - K, 0), B) ** 2
                parent = min(max(x + y - K / jump, 0), 2 * B) ** 2
                loss = reward(x) if y < line else 0
                assert (1 + beta) * reward(x) + reward(y) <= parent + beta * loss
                if loss:
                    missed += 1
                    assert loss <= 4 * sum(t*t for t in levels
                                           if x >= t and y < 2*beta*t)
                # The neighboring probability is charged at Ra/64.
                assert sum(t*t for t in levels if x >= t / (64 * 10**8)) <= (
                    2 * jump**2 * parent)
                saturated += min(x, y) >= B + K
                count += 1
    assert min(missed, saturated) > 0
    print(f"Cap and payment {count}, positive loss {missed}, both capped {saturated}")


def trees():
    # Each internal node uses two equal lengths, allowing repeated vertices.
    # Check the lift on every possible winner as well as the actual choices.
    count = correction = 0
    for n in range(3, 10):
        depth = (n-1).bit_length()
        for x in product((0, 1), repeat=n):
            p = choices(x)
            def mean(b, l):
                return F(sum(x[i % n] for i in range(b, b+l)), l)
            sums = [mean(0, 2**depth)] * n
            for j in range(depth):
                l = 2**(depth-j-1)
                for b in range(0, 2**depth, 2*l):
                    counts = Counter(i % n for i in range(b, b+l))
                    counts.subtract(i % n for i in range(b+l, b+2*l))
                    w = [F(counts[i], 2*l) for i in range(n)]
                    diff = sum(v*y for v, y in zip(w, x))
                    assert diff == mean(b, l) - mean(b, 2*l)
                    assert sum(w) == 0 and sum(map(abs, w)) <= 1
                    tv = sum(map(abs, slopes(w)))
                    lifted = sum(w[v] for v in p)
                    assert abs(lifted) <= tv <= F(2, l)
                    correction += lifted != 0
                    R = min(2*n, 6*l)
                    assert R * 2**j <= 8*n
                    for i in range(2*n):
                        for winner in (i//2, (i//2+1) % n):
                            if w[winner]:
                                assert (i - 2*(b-1)) % (2*n) <= R
                    for i in range(b, min(b+2*l, n)):
                        sums[i] += diff if i < b+l else -diff
                    count += 1
            assert tuple(sums) == x
    assert correction > 0
    print(f"Tree contrasts {count}, nonzero lifted mass {correction}")


def windows():
    # Read each list both ways. Include lists that are not Markov trajectories,
    # since the column and excess-age estimates must hold on every list.
    rng = Random(9)
    count = pairs = 0
    for n in (3, 4, 7):
        N, k = 2*n, 5
        for trial in range(5):
            x = (0,)*n
            path = []
            for _ in range(2*k):
                if trial % 2:
                    x = tuple(rng.randrange(-3, 4) for _ in range(n))
                path.append(choices(x))
                x = add(x, rng.choice(path[-1]))
            for T in (0, 1, k):
                # Enumerate all missed subintervals of length strictly over T.
                long = sum(all(p[i] != p[i-1] for p in path[s:t])
                           for s in range(2*k) for t in range(s+T+1, 2*k+1)
                           for i in range(N))
                for seq in (path, path[::-1]):
                    age = [0]*N
                    excess = 0
                    matrix = [list(map(F, row)) for row in identity(N)]
                    fuel = 10000*F(2*k*N*(T+1)+long, k)
                    arcs = (1, n, N)
                    summed = dict.fromkeys(arcs, 0)
                    for s, p in enumerate(seq):
                        if s >= k:
                            cols = list(zip(*matrix))
                            peak = max(sum((x - F(1, N))**2 for x in col) for col in cols)
                            worst = max(sum(map(abs, slopes(row))) for row in matrix)
                            assert k*max(peak, worst) <= fuel
                            assert k*k*peak <= N*fuel*fuel
                            differences = [sum(abs(x-y) for x, y in zip(cols[i], cols[i-1]))
                                           for i in range(N)]
                            for r in arcs:
                                osc = min(2, max(sum((differences*2)[i:i+r]) for i in range(N)))
                                bound = min(4*peak, worst*osc)
                                for i in range(N):
                                    for d in range(1, r+1):
                                        j = (i+d) % N
                                        assert sum((x-y)**2 for x, y in zip(cols[i], cols[j])) <= bound
                                        pairs += 1
                                summed[r] += osc
                        evolve(matrix, p)
                        age = [0 if p[i] == p[i-1] else age[i]+1 for i in range(N)]
                        excess += sum(max(t-T, 0) for t in age)
                    assert excess == long
                    for r, value in summed.items():
                        fee = 2*k*r*(T+1)+long
                        for g in (F(1), F(7, 3)):
                            assert g*value <= N*(2*fuel+129*g*g*fee/k)
                            count += 1
    print(f"Column comparisons {pairs}, moving-arc windows {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are checked.")
    moments()
    valley()
    caps()
    trees()
    windows()
