"""Local checks for the greedy cycle paper. Python 3.9+, no downloads."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random
from math import sqrt
from pathlib import Path
from measure import exact_gap, points

def choices(x):
    n = len(x)
    return tuple(i if x[i] + t <= x[(i+1)%n] else (i+1)%n
                 for i in range(n) for t in (0, 1))

def add(x, i):
    return x[:i] + (x[i]+1,) + x[i+1:]

def gap(x):
    return max(x) - min(x)

def sign(v):
    return (v > 0) - (v < 0)

def slopes(x):
    return [a-b for a,b in zip(x,x[1:]+x[:1])]

def exact():
    for n,value in [(3,F(7501,6561)),(4,F(2781707,2097152)),(5,F(43188827,25000000))]:
        dist = {(0,)*n:1}
        for _ in range(10):
            new = {}
            for x,c in dist.items():
                for i in choices(x):
                    y = add(x,i)
                    new[y] = new.get(y,0)+c
            dist = new
        assert F(sum(gap(x)*c for x,c in dist.items()),(2*n)**10) == value
        assert exact_gap(n, 10) == value
    print("Three exact gap expectations at ten jobs agree.")

@lru_cache(maxsize=20000)
def fit(x,a):
    # Pool adjacent violators for the transformed observations x[i]+a*i.
    pools = []
    for i,v in enumerate(x):
        pools.append((v+a*i,1))
        while len(pools)>1 and pools[-2][0]*pools[-1][1] > pools[-1][0]*pools[-2][1]:
            s,m = pools.pop()
            t,l = pools.pop()
            pools.append((s+t,l+m))
    z = []
    for s,m in pools:
        for _ in range(m):
            z.append(x[len(z)]+a*len(z)-s/m)
    return tuple(z),sum(u*u for u in z)

def check_fit(x,a,m):
    n = len(x)
    g = slopes(x)
    r = [F(choices(x).count(i),2) for i in range(n)]
    assert sum(r)==n and all(2*r[i]==2+sign(g[i-1])-sign(g[i]) for i in range(n))
    z,energy = fit(x[:m],a)
    z = z+(0,)*(n-m)
    w = 0
    deficit = 0
    drift = 0
    for i in range(n):
        w += z[i]
        assert w>=0 and (i<m-1 or w==0)
        if i<m-1:
            assert g[i]-z[i]+z[i+1]<=a
        if w>0:
            assert g[i]-z[i]+z[i+1]==a
            deficit += 1-sign(g[i])
        diff = fit(add(x,i)[:m],a)[1]-energy
        assert 2*z[i] <= diff <= 2*z[i]+int(i<m)
        drift += r[i]*diff
    linear = 2*sum(v*u for v,u in zip(r,z))
    assert linear <= -a*deficit
    assert drift <= sum(r[:m])-a*deficit
    return int(deficit>0)

def projection(rng):
    active = count = 0
    for n in range(3,7):
        for x in product(range(3),repeat=n):
            for m in (n-1,n):
                active += check_fit(x,F(1,3),m)
                count += 1
    # Large wedges and arbitrary plateaux, including ties on either side.
    for _ in range(400):
        n = rng.randrange(4,15)
        x = tuple(rng.choice([0,0,1,-1,10**6,-10**5]) for _ in range(n))
        active += check_fit(x,F(rng.randrange(1,20),7),rng.randrange(2,n+1))
        count += 1
    assert active>0
    print(count,"exact projections and all increments,",active,"with positive active deficit.")

def outer(rng):
    # Test activity in the larger interval directly under a bounded negative sum.
    M = 10**9
    for trial in range(120):
        R = rng.randrange(1,14)
        g = [rng.randrange(-10,11) for _ in range(16*R)]
        g[rng.randrange(6*R,11*R)] += M
        x = [0]
        for v in g:
            x.append(x[-1]-v)
        z,e = fit(tuple(x),F(M,10**6*R))
        assert e*10**7>=R*M*M
        assert all(sum(z[:i+1])>0 for i in range(7*R-1,10*R+1))
    print("120 outer fits active across all tested central cuts.")

def small_slopes():
    # Include the linear rise, both bends, the flat tail, ties and a
    # spatial cutoff that can change when either endpoint gets a job.
    count = 0
    for b,e in [(F(4),F(1,12)),(F(11,2),F(1,15))]:
        B = 3*b*(3*b/e+1)
        phi = [F(0)]
        for j in range(int(3*b/e)+4):
            phi.append(phi[-1] + max(0,min(j+F(1,2),3*b-e*j)))
        assert phi[-1]==phi[-2] and max(phi)<=B
        def cutoff(x):
            return min(F(1),max(F(0),F(x[0]-x[2]+1,5)))
        for z in range(2-len(phi),len(phi)-1):
            v = phi[abs(z)]
            assert phi[abs(z+1)]+phi[abs(z-1)]-2*v >= int(abs(z)<=b)-e
            for a,c in product([-1,0,1],repeat=2):
                x = (z+a,z,0,-c)
                u = cutoff(x)
                changes = [add(x,i) for i in choices(x)]
                d = max(abs(cutoff(add(x,i))-u) for i in range(4))
                Lu = sum(cutoff(y)-u for y in changes)/2
                Lf = sum(cutoff(y)*phi[abs(y[1]-y[2])]-u*v for y in changes)/2
                D = 4-sign(a)-2*sign(z)-sign(c)
                assert u*int(abs(z)<=b) <= Lf+B*abs(Lu)+e*u+3*b/2*(D*u+8*d)
                count += 1
    print(count,"localized slope tests with exact one-job rates.")

def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def evolve(B,p):
    cells = [[] for _ in range(len(p)//2)]
    for i,v in enumerate(p):
        cells[v].append(i)
    for row in B:
        for group in cells:
            if group:
                value = sum(row[i] for i in group)/len(group)
                for i in group:
                    row[i] = value

def diffs(row):
    return [abs(a-b) for a,b in zip(row,row[1:]+row[:1])]

def energy(row):
    return sum((a-1/len(row))**2 for a in row)

def pay(rows,hits,k,limit):
    N = len(rows[0])
    ds = list(map(diffs,rows))
    es = list(map(energy,rows))
    us = list(map(sum,ds))
    for s in range(3*k):
        assert abs(us[s]-2*gap(rows[s]))<1e-10
        q = sum(ds[s][i]**2 for i in range(N) if hits[s][i])
        c = sum(max(0,ds[s][i]-ds[s+1][i]) for i in range(N) if not hits[s][i])
        assert q <= 4*(es[s]-es[s+1])+1e-10 and c <= us[s]-us[s+1]+1e-10
    qsum = csum = 0
    counts = [0,0,0]
    for s in range(k,2*k):
        for i in range(N):
            a = s
            while a>0 and not hits[a-1][i]:
                a -= 1
            b = s+1
            while b<3*k and not hits[b][i]:
                b += 1
            mu = 1+(s-a)+(b-s-1)+int(not hits[s][i])
            t = s
            while t<3*k and not hits[t][i]:
                t += 1
            if t-s>=limit:
                assert mu>=limit
                counts[0]+=1
                continue
            c = sum(max(0,ds[u][i]-ds[u+1][i]) for u in range(s,t))
            q = ds[t][i]**2/mu
            assert ds[s][i] <= sqrt(q*mu)+c+1e-10
            qsum += q
            csum += c
            counts[1]+=int(c>1e-9)
            counts[2]+=int(q>1e-9 and s<t)
    assert qsum<=4*es[k]+1e-9 and csum<=limit*us[k]+1e-9
    return counts

def arc_charge(rows,hits,k):
    # Use the same maximizing arc for all rows, switching it every step.
    N = len(rows[0])
    for L in (0.25, 2.0, float(k)):
        age = [0]*N
        w = [0]*N
        balance = [0.0]*N
        for s in range(k,2*k):
            width = 1+s%(N//2)
            B = rows[s]
            def score(j):
                return sum(abs(row[j]-row[(j+width)%N]) for row in B)
            peak = max(range(N),key=score)
            arc = [(peak+j)%N for j in range(width)]
            for j,row in enumerate(B):
                variation = sum(abs(row[i]-row[(i+1)%N]) for i in arc)
                balance[j] += L*variation-129*sum(1+age[i] for i in arc)
            for i in range(N):
                if hits[s][i]:
                    w[i] = age[i] = 0
                else:
                    if age[i]+1<=L and i in arc:
                        w[i]+=1
                    age[i]+=1
                    assert 0<=w[i]<=min(age[i],L)
        for j,v in enumerate(balance):
            row = rows[k][j]
            assert v<=L*L*(sum(diffs(row))+energy(row)/64)+1e-8

def single_charge():
    # Exact potential accounting at small rational ages and both hit outcomes.
    count = 0
    for a in range(5):
        for L in (F(1,4),F(1),F(3),F(6),F(512)):
            for w,z,d,e,hit in product((F(0),min(a,L)),(0,F(1,3),1),
                                       (0,F(1,4),1),(0,F(1,4),1),(0,1)):
                if hit and e:
                    continue
                def potential(t,v):
                    return L*t*v-64*t*t
                new = 0 if hit else w+(z if a+1<=L else 0)
                charge = d*d/F(256) if hit else max(0,d-e)
                assert (L*z*d-129*z*(a+1)+potential(w,d)
                        <= potential(new,e)+L*L*charge)
                count+=1
    print(count,"exact local weight inequalities.")

def sample(rng):
    counts = [0]*3
    runs = 0
    for n in (3,4,5,8,13):
        for test in range(8):
            k = n*2
            x = (0,)*n
            history = []
            for _ in range(3*k):
                if test%2:
                    x = tuple(rng.randrange(-3,4) for _ in range(n))
                p = choices(x)
                history.append(p)
                x = add(x,rng.choice(p))
            for direction in (history,history[::-1]):
                hits = [[a==b for a,b in zip(p,p[1:]+p[:1])] for p in direction]
                rows = [identity(2*n)]
                for p in direction:
                    B = [row[:] for row in rows[-1]]
                    evolve(B,p)
                    rows.append(B)
                arc_charge(rows,hits,k)
                for seq in zip(*rows):
                    new = pay(seq,hits,k,k//2)
                    counts = [a+b for a,b in zip(counts,new)]
                    runs += 1
    assert min(counts)>0
    print(runs,"row histories, long waits, cancellations and delayed nonzero hits",counts)

def tagged(rng):
    # Enumerate all futures of length two. Compare the contrast response
    # to the projected columns, including the nonuniform terminal cell sizes.
    observed = 0
    for n in (3,4,5):
        N = 2*n
        for trial in range(4):
            x = tuple(rng.randrange(-2,3) for _ in range(n))
            w = [F(1)-F(1,n)]+[F(-1,n)]*(n-1)
            lhs = [F(0)]*N
            rhs = [F(0)]*N
            for path in product(range(N),repeat=2):
                y = x
                B = [list(map(F,row)) for row in identity(N)]
                for a in path:
                    p = choices(y)
                    evolve(B,p)
                    y = add(y,p[a])
                W = [w[v] for v in choices(y)]
                observed += int(sum(W)!=0)
                for j,v in enumerate(choices(x)):
                    z = add(x,v)
                    for a in path:
                        z = add(z,choices(z)[a])
                    lhs[j] += sum((z[i]-y[i])*w[i] for i in range(n))
                    rhs[j] += sum((b-F(1,N))*c for b,c in zip(B[j],W))
            assert [a-sum(lhs)/N for a in lhs]==rhs
    assert observed>0
    print("Exact tag identities,",observed,"paths with nonzero lifted contrast mass.")

def weighted():
    # Split the ring into two paths and check every proper vertex set.
    count = 0
    for n in (4, 6, 8, 10):
        m, eps = n//2, F(1, n**8)
        change = (1-eps)/m
        rates = [1+change]*m + [1-change]*m
        edges = [(i, (i+1)%n, r) for i, r in enumerate(rates)]
        A = frozenset(range(m+1))
        assert sum(rates) == n and change < F(2, n)
        def slack(S):
            return len(S)-sum(r for i,j,r in edges if i in S and j in S)
        for mask in range(1, 2**n-1):
            S = {i for i in range(n) if mask >> i & 1}
            assert slack(S) == eps if S == A else slack(S) >= F(1, m)
        if n >= 8:
            # A separate isolated vertex adds a component without a slow edge.
            assert slack(A | {m+2}) == 1+eps
        if n > 6:
            continue
        a, b = len(A), n-len(A)
        kappa = F(1,a)+F(1,b)
        def stats(x):
            D = F(sum(x[:a]),a)-F(sum(x[a:]),b)
            Q = sum(z*z for z in x)-F(sum(x)**2,n)
            return Q, D, Q-max(D,0)**2/kappa
        for x in product((-3,0,2),repeat=n):
            Q,D,V2 = stats(x)
            L = max(0, min(x[:a])-max(x[a:]))
            R = gap(x)-L
            assert 0 <= V2 <= n*R*R and (gap(x)-D)**2 <= 16*V2
            H = dQ = dD = variance = dV2 = 0
            for i,j,r in edges:
                for v in (i,j):
                    if x[v] > min(x[i],x[j]):
                        continue
                    rate = r/2 if x[i] == x[j] else r
                    if v in A and not {i,j} <= A:
                        H += rate
                    q,d,w = stats(add(x,v))
                    dQ += rate*(q-Q)
                    dD += rate*(d-D)
                    variance += rate*(d-D)**2
                    dV2 += rate*(w-V2)
            layers = sum(slack({i for i,z in enumerate(x) if z>=h})
                         for h in range(min(x)+1,max(x)+1))
            assert dQ == n-1-2*layers
            assert dD == kappa*(H-eps)
            assert variance == kappa*(1+(F(1,a)-F(1,b))*(H-eps))
            assert dV2 <= n-1-2*eps*L-2*F(R,m)-2*max(D,0)*(H-eps)
            assert not H or D*D <= 4*V2
            count += 1
    print(count, "unequal-rate drift checks and all cuts of four weighted cycles.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    rng = Random(20261227)
    exact()
    projection(rng)
    outer(rng)
    small_slopes()
    single_charge()
    sample(rng)
    tagged(rng)
    weighted()
    assert Path("measurements.tex").read_text().splitlines() == list(points())
    print("Recomputed Figure 2, including all three exact cubic horizons.")
