"""Check the short directed seam runs and reconstruct a finite band certificate."""
from itertools import groupby, product

from band_orders import advance, recognize, schedule
from longitudinal_code import valid_order
from strip_join import hinges, orders


def promised(n, labels):
    """Check middle direction, the local parity rule, and the two run limits."""
    from closure import maekawa
    if not maekawa(n,labels):
        return False
    seams = [[],[]]
    for (a,b,page),bit in zip(hinges(3,n),labels):
        r,c = divmod(a,n)
        forward = int(bit) == ((r+c)%2)
        if page < 2:
            if r==1 and not forward:
                return False
        else:
            seams[r].append(forward)
    return all(sum(1 for _ in group)<=2 for seam in seams for _,group in groupby(seam))


def labels_of(n, order):
    rank = {v:i for i,v in enumerate(order)}
    return ''.join(str(int(rank[a]>rank[b]) ^ (sum(divmod(a,n))%2))
                   for a,b,_ in hinges(3,n))


def certificate(n, order):
    rank = {v:i for i,v in enumerate(order)}
    low, high = rank[n], rank[2*n-1]

    def side(v):
        return -1 if rank[v]<low else 1 if rank[v]>high else 0

    def group(v):
        r,c = divmod(v,n)
        if r!=1 and (c<3 or c+3>=n):
            return ('exception',v)
        s = side(v)
        if not s:
            return ('middle',0)
        long = any(side(u)==-s for u in (v-1,v+1))
        return ('exterior',s,long)

    runs = [(g,list(items)) for g,items in groupby(order,key=group)]
    assert len(runs)<=29
    tags = {}
    for j,(g,items) in enumerate(runs):
        decreasing = g[0]=='exterior'
        band = 2*j+int(decreasing)
        bound = None
        for v in items:
            base = (-1 if decreasing else 1)*(v%n)
            if bound is None or base>bound:
                bound,tie = base,0
            else:
                tie += 1
            assert 0<=bound-base<=6 and tie<21
            tags[v] = band,bound-base,tie
    return tags


def check_order(n, order):
    labels = labels_of(n,order)
    assert promised(n,labels)
    tags = certificate(n,order)
    state = ((),frozenset())
    for j,specs in enumerate(schedule(n,labels)):
        state = advance(state,[tags[r*n+j] for r in range(3)],specs,6)
        assert state is not None


def escaped_family(k):
    # Isolated second minuses in the top row escape to the first gap.
    n = 3*k
    top = list(range(n-2,-1,-3))
    for i in range(n):
        if i%3==1:
            top.append(n+i)
        elif i%3==0:
            top.extend((i,n+i))
        else:
            top.extend((n+i,i))
    # Duplicate the middle row with alternating pair order to fill the lower row.
    return tuple(w for v in top for w in ((v,) if v<n else
                 ((v,v+n) if (v-n)%2==0 else (v+n,v))))


def both_extremes(k):
    signs = '--+'*k + '--++' + '-++'*k
    n = len(signs)
    early = [i for i in range(1,n) if signs[i-1:i+1]=='--']
    late = [i for i in range(n-1) if signs[i:i+2]=='++']
    strip = early[::-1]
    for i,sign in enumerate(signs):
        if i in early or i in late:
            strip.append(n+i)
        else:
            strip.extend((i,n+i) if sign=='-' else (n+i,i))
    strip.extend(late[::-1])
    return tuple(z for v in strip for z in ((v,) if v>=n else
                 ((v,v+2*n) if v%2==0 else (v+2*n,v))))


def recognize_class(n,labels):
    """Decide an input in the promise class; reject locally invalid assignments."""
    from closure import maekawa, problem, close, witness
    schedule(n,labels)  # validate the raw MV input
    if not maekawa(n,labels):
        return False
    if not promised(n,labels):
        raise ValueError("expected an increasing middle row and directed seam runs of length at most two")
    # A fixed finite front end avoids expanding the large automaton on small maps.
    if n<=24:
        edges,pairs = problem(n,labels)
        return witness(n,edges,pairs,close(n,edges,pairs)) is not None
    return recognize(n,labels)


def check():
    for n in range(1,5):
        columnwise = set()
        realized = set()
        count = 0
        for order in orders(3,n):
            bits = labels_of(n,order)
            if all(v%n==i//3 for i,v in enumerate(order)):
                columnwise.add(bits)
            if promised(n,bits):
                realized.add(bits)
                check_order(n,order)
                count += 1
        signs = [s for s in product((0,1),repeat=n)
                 if all(sum(1 for _ in g)<=2 for _,g in groupby(s))]
        for top,bottom in product(signs,repeat=2):
            bits = []
            for a,_,page in hinges(3,n):
                r,c = divmod(a,n)
                if page<2:
                    seam = top if r==0 else bottom
                    forward = r==1 or seam[c]!=seam[c+1]
                else:
                    forward = top[c] if r==0 else not bottom[c]
                bits.append(str(int(not forward)^((r+c)%2)))
            labels = ''.join(bits)
            assert promised(n,labels)
            assert recognize_class(n,labels)==(labels in realized)
        if n<=2:
            for word in product('01',repeat=5*n-3):
                bits = ''.join(word)
                assert recognize(n,bits,1,0)==(bits in columnwise)
        print(f"Width {n}: verified {count} promised stacks.")
    for k in (3,5,10):
        n = 3*k
        order = escaped_family(k)
        bits = labels_of(n,order)
        from closure import problem
        assert valid_order(order,problem(n,bits)[0])
        check_order(n,order)
    for k in (1,3,8):
        order = both_extremes(k)
        n = len(order)//3
        bits = labels_of(n,order)
        assert valid_order(order,problem(n,bits)[0])
        check_order(n,order)
        if n<=24:
            assert recognize_class(n,bits)
    # With a minus run of length three an interior pair can instead be far
    # from home in an internal gap, invalidating the localization lemma.
    n,i = 20,14
    strip = []
    for j in range(n):
        if j in (i,i+1):
            strip.append(n+j)
        else:
            strip.extend((n+j,j) if j%2==0 else (j,n+j))
        if j==0:
            strip.extend((i+1,i))
    order = tuple(z for v in strip for z in ((v,) if v<n else
                  ((v,v+n) if (v-n)%2==0 else (v+n,v))))
    assert valid_order(order,problem(n,labels_of(n,order))[0])
    assert order.index(n)<order.index(i+1)<order.index(i)<order.index(n+1)
    print("Verified two exterior regions and crossing-free long hinges through width 52.")


if __name__=='__main__':
    check()
