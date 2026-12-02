"""Compute every incident change in two explicit block examples."""

def endpoint_profiles(rows):
    """For each tuple size, count tuples and pin either endpoint of an outer run."""
    n=len(rows)
    bound=1<<n
    starts=[[0]*n for _ in range(bound)]
    ends=[[0]*n for _ in range(bound)]
    covers=[[0]*(n+1) for _ in range(bound)]
    covers[0][0]=1
    singles=[0]*bound
    for mask in range(1,bound):
        for v in range(n):
            if mask>>v&1:
                rest=mask^(1<<v)
                ends[mask][v]=sum(ends[rest][u] for u in range(n) if rows[u]>>v&1) if rest else 1
                starts[mask][v]=sum(starts[rest][u] for u in range(n) if rows[v]>>u&1) if rest else 1
        singles[mask]=sum(ends[mask])
        first=mask
        while first:
            rest=mask^first
            for k in range(rest.bit_count()+1):
                covers[mask][k+1]+=singles[first]*covers[rest][k]
            first=(first-1)&mask
    # Convert exact support to support contained in the specified set.
    for v in range(n):
        for mask in range(bound):
            if mask>>v&1:
                for k in range(n+1):
                    covers[mask][k]+=covers[mask^(1<<v)][k]
    front=[[0]*(n+1) for _ in rows];back=[[0]*(n+1) for _ in rows]
    for mask in range(1,bound):
        free=bound-1-mask
        for v in range(n):
            if mask>>v&1:
                for k in range(free.bit_count()+1):
                    front[v][k+1]+=starts[mask][v]*covers[free][k]
                    back[v][k+1]+=ends[mask][v]*covers[free][k]
    for k in range(1,n+1):
        assert sum(row[k] for row in front)==sum(row[k] for row in back)==covers[-1][k]
    return covers[-1],front,back

def circle(n):
    return [sum(1<<((v+d)%n) for d in range(1,n//2+1)) for v in range(n)]

def chain(n):
    return [sum(1<<w for w in range(v+1,n)) for v in range(n)]

def run(blocks):
    sizes=list(map(len,blocks))
    profiles=list(map(endpoint_profiles,blocks))
    # For each vertex compute gains in cut objective from incoming paths from A
    # and outgoing paths to B,C. Sum each maximal list of block runs separately.
    incoming=[[0]*n for n in sizes];outgoing=[[0]*n for n in sizes]
    for s in range(3):
        used=[0]*3
        for length in range(1,sum(sizes)+1):
            e=(s+length-1)%3
            used[e]+=1
            if used[e]>sizes[e]:break
            if s==0:
                mult=1
                for k in range(3):
                    if k!=e: mult*=profiles[k][0][used[k]]
                for v,back in enumerate(profiles[e][2]):incoming[e][v]+=mult*back[used[e]]
            if e!=0:
                mult=1
                for k in range(3):
                    if k!=s: mult*=profiles[k][0][used[k]]
                for v,front in enumerate(profiles[s][1]):outgoing[s][v]+=mult*front[used[s]]
    print('block sizes',*sizes)
    for k,base in enumerate(blocks):
        deltas=[(i-o-1 if k==0 else o-i-1) for i,o in zip(incoming[k],outgoing[k])]
        degrees=[row.bit_count()+sizes[(k+1)%3]+(k!=0) for row in base]
        print('ABC'[k],'degrees',*degrees,'incident changes',*deltas)
        assert min(degrees)>=sizes[0] and min(deltas)>=0
    print('pivot degree',sizes[0])
    return profiles

def main():
    run([circle(7),chain(4),chain(8)])
    # Flip the edge joining the least and greatest of the bottom three to get a triangle.
    c=chain(13);c[10]^=1<<12;c[12]^=1<<10
    a=circle(13)
    b=[row&255 for row in circle(9)[:8]]
    p=run([a,b,c])
    print('h_A(8), h_A(9)',*p[0][0][8:10])

if __name__=='__main__':main()
