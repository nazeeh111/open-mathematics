"""Finite checks of simultaneous changes, prefix repairs, and the averaging formula."""
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
from collections import Counter


def vector(x, y):
    return [a-b for a,b in zip(x,y)]


def mean_perturbation():
    for n in range(9,34):
        m = n//2
        A, B = range(m), range(m,2*m)
        def direct(i,j):
            return sum(abs((i+s)%n-(j+s)%n) for s in range(n))
        u = Fraction(sum(direct(i,j) for i,j in permutations(A,2)), m*(m-1))
        v = Fraction(sum(direct(i,j) for i,j in product(A,B)), m*m)
        assert u == Fraction((m+1)*(2*n-m),3)
        assert (v-u)/2 == Fraction((n-2)*(n-1+2*(n%2)),12)
        assert 500*(v-u) >= 60*n*n
        if n%2:
            assert sum(direct(i,n-1)*3 for i in A)==m*n*(n+1)
            Z = [[0]*n for _ in range(n)]
            for i,j,k in ((0,2,1),(0,3,-1),(1,2,-1),(1,3,1)):
                Z[i][j]=Z[j][i]=k
            result = [[0]*n for _ in range(n)]
            for j in range(n):
                ys = [u for u in range(n) if u!=j]
                for a in ys:
                    total = 0
                    for b in ys:
                        if a!=b:
                            z = Z[a][b]*(n-3)+Z[a][j]+Z[b][j]
                            total+=z
                            result[a][b]+=z
                    assert total==0
            assert all(result[i][j]==(n-4)*(n-1)*Z[i][j] for i,j in permutations(range(n),2))
    for q in (3,4):
        for r in product((-1,1),repeat=q):
            for i in range(q):
                row=[(r[i]+r[j]-Fraction(sum(r),q-1))/(q-2) for j in range(q) if i!=j]
                assert sum(row)==r[i] and sum(map(abs,row))<=3
    print("halves, deletion averages and clique corrections checked")


def mixed(rng):
    # Ranks at common distance g in the middle, with the other pairs outside.
    for b in (8,9,16,31):
        for _ in range(80):
            f=list(range(b))
            rng.shuffle(f)
            k = b//4
            middle = [(k+i,2*k+i) for i in range(k)]
            outer = [(i,3*k+i) for i in range(k)]
            c=[v*7 for v in range(b)]
            def change(pairs):
                trans=list(range(b))
                for i,j in pairs:
                    trans[i],trans[j]=j,i
                return [trans[x] for x in f]
            x,y,z=change(middle),change(outer),change(middle+outer)
            A=[int(k<=v<2*k)-int(2*k<=v<3*k) for v in f]
            B=[int(v<k)-int(3*k<=v<4*k) for v in f]
            def dist(p,i,j):return abs(c[p[i]]-c[p[j]])
            for i in range(b):
                assert sorted([f[i],z[i]])==sorted([x[i],y[i]])
                for j in range(b):
                    d=dist(x,i,j)+dist(y,i,j)-dist(f,i,j)-dist(z,i,j)
                    assert d==2*(7*k)*(A[i]*B[j]+B[i]*A[j])
    print("all entries of 320 four-pattern changes checked, with idle labels")


def moments(rng):
    for b in range(4,14):
        M=[[0]*b for _ in range(b)]
        for _ in range(60):
            u,v,x,y=rng.sample(range(b),4)
            for i,j,a in ((u,x,1),(v,x,-1),(u,y,-1),(v,y,1)):
                M[i][j]+=a
                M[j][i]+=a
        E=sum(x*x for row in M for x in row)
        q=sum((M[u][x]-M[v][x]-M[u][y]+M[v][y])**2
              for u,v,x,y in permutations(range(b),4))
        assert q==4*(b-1)*(b-2)*E
        if b in (8,9):
            e2=e4=count=0
            for u,v,x,y,w,z,p,q in permutations(range(b),8):
                s=sum(M[a][c]-M[a][d]-M[h][c]+M[h][d]
                      for (a,h),(c,d) in product(((u,v),(x,y)),((w,z),(p,q))))
                e2+=s*s
                e4+=s**4
                count+=1
            assert e2*b*(b-3)==count*16*E
            assert e4<=count*144*E*E
    print("disjoint second differences and signed moments checked")


def route(rng):
    for b in (3,6,17,52):
        for trial in range(15):
            X=[rng.randint(-3*b,3*b) for _ in range(b)]
            Y=X.copy()
            rng.shuffle(Y)
            z=vector(X,Y)
            supply=[i for i,x in enumerate(z) for _ in range(x)]
            demand=[i for i,x in enumerate(z) for _ in range(-x)]
            assert len(supply)==len(demand)
            edges=Counter()
            for j,(a,c) in enumerate(zip(supply,demand)):
                for pair in [(a,j%b),(j%b,c)]:
                    if pair[0]!=pair[1]:edges[pair]+=1
            H=max(map(abs,z))
            assert max(edges.values(),default=0)<=2*((H+b-1)//b)
            net=[0]*b
            for (u,v),cnt in edges.items():
                net[u]+=cnt
                net[v]-=cnt
            assert net==z
    print("60 exact integral routings through intermediate labels checked")


def stars(rng):
    # Give every exceptional edge in the cycle its own integral slack.
    # Use small symmetric zero-sum inputs made from signed four-cycles.
    tests = 0
    for t in (5, 6, 17, 30, 41):
        for _ in range(12):
            E = [[0]*t for i in range(t)]
            for _ in range(t*t):
                a, b, c, d = rng.sample(range(t), 4)
                for u, v, val in [(a,b,2),(b,c,-2),(c,d,2),(d,a,-2)]:
                    E[u][v] += val
                    E[v][u] += val
            assert not any(map(sum, E))
            pairs = [(i,j) for i in range(t) for j in range(i+1,t)
                     if (j-i) not in (1,t-1)]
            z = [[0]*t for _ in range(t)]
            adj = [set() for _ in range(t+1)]
            for i,j in pairs:
                y = E[i][j]//2
                z[i][j] = z[j][i] = y//2
                if y % 2:
                    adj[i].add(j)
                    adj[j].add(i)
            for i in range(t):
                if len(adj[i]) % 2:
                    adj[i].add(t)
                    adj[t].add(i)
            for start in range(t+1):
                v = start
                while adj[v]:
                    j = min(adj[v])
                    adj[j].remove(v)
                    adj[v].remove(j)
                    if t not in (v, j):
                        z[v][j] += 1
                    v = j
                assert v == start
            assert not any(adj)
            maxE = max(abs(v) for row in E for v in row)
            for i in range(t):
                incident = sum(E[i][j] for j in range(t)
                               if (j-i) % t not in (1,t-1))
                assert abs(4*sum(z[i])-incident) <= 2
                z[i][(i+1) % t] = -sum(z[i])
                assert not sum(z[i]) and max(map(abs,z[i])) <= maxE+1
            # Use a star for transport, recording every occupied binary scale.
            accum = [[0]*t for _ in range(t)]
            for i in range(t):
                hub = (i+1) % t
                for j, value in enumerate(z[i]):
                    if j == hub or not value:
                        continue
                    for k in range(abs(value).bit_length()):
                        if (abs(value) >> k) & 1:
                            step = (1 if value > 0 else -1) * 2**(k+1)
                            for x,y,v in ((i,j,step),(i,hub,-step)):
                                accum[x][y] += v
                                accum[y][x] += v
            assert all(accum[i][j] == E[i][j] for i,j in pairs)
            tests += len(pairs)
    print(f"Euler rounding and integer changes on {tests} nonedges checked")


if __name__=="__main__":
    rng=Random(260308322)
    mean_perturbation()
    mixed(rng)
    moments(rng)
    route(rng)
    stars(rng)
