"""Construct optimum cycles by peeling triangles and pentagons.

solve_fast assumes a valid bipyramid in cyclic order with positive pole A.
The signed boundary and the cycle are checked against the actual coordinates.
Use construct.solve to cross-check the answers on small inputs.
"""
from cost import cycle_cost, span
from construct import A, B, side, insert, check_cycle, local_cycle
from path import cell, row, outside, check_shell


def solve_fast(a,b,vertices,marked):
    """As in construct.solve, the two poles may not occur in one cell."""
    v=tuple(vertices)
    p=dict(enumerate(v))|{A:a,B:b}
    m=len(v)
    M=set(marked)
    answer=cycle_cost(v,M)
    if answer is None or (m==3 and not M):
        return None
    original={side(i,(i+1)%m) for i in M}
    sites=tuple(range(m))
    pending=[]
    cost=answer
    while len(sites)>9:
        n=len(sites)
        found=False
        # Try all ears with at most one mark, then all full pentagons.
        for width in (3,5):
            for j in range(n):
                U=sites[j:]+sites[:j]
                marked_here=[(i+j)%n in M for i in range(n)]
                face=U[:width]
                hits=sum(marked_here[:width-1])
                if width==3 and hits>1 or width==5 and hits!=4:
                    continue
                edge=side(face[0],face[-1])
                local={side(face[i],face[i+1]) for i in range(width-1)
                       if marked_here[i]}|{edge}
                seq=local_cycle(p,face,local)
                if seq is None:
                    continue
                V=U[width-1:]+U[:1]
                next_marks={i for i,b0 in enumerate(marked_here[width-1:]) if b0}|{len(V)-1}
                wanted=cost-(width-3)
                if wanted<0 or cycle_cost([p[z] for z in V],next_marks)!=wanted:
                    continue
                pending.append((edge,seq))
                M,sites,cost=next_marks,V,wanted
                found=True
                break
            if found:
                break
        assert found,(m,n,cost)
    # The small predicate in construct.solve checks axial side signs that
    # need not hold for a subpolygon. Use its interval routine directly.
    from construct import intervals
    marks={side(sites[i],sites[(i+1)%len(sites)]) for i in M}
    order=intervals(p,sites,marks)
    assert order is not None
    for edge,part in reversed(pending):
        order=insert(order,part,edge)
    check_cycle(p,m,original,order)
    assert answer==sum(len(c)==4 and c[0]>=0 for c in order)
    return answer,order


def path_fast(a,b,v,marked):
    n=len(v)
    M=set(marked)
    split=span(a,b,v,M)
    marks={side(i,(i+1)%n) for i in M}
    width=None if split is None else split[2]-split[0]
    if width is None or width>=n-2:
        order=row(tuple(range(n)),marks)
        if (0,n-1) in marks:
            order.append((0,n-1))
    else:
        i,j,k=split
        z=tuple(range(n))*2
        order=outside(z[i:j+1],marks)
        order+=[cell(A,B,t%n,(t+1)%n) for t in reversed(range(k,i+n))]
        order+=outside(z[j:k+1],marks)[::-1]
    check_shell(a,b,v,order)
    assert len(order)==len(set(order))==len(marks)+min(2*n-4,n+(width or n)-2)
    assert {e for e in order if len(e)==2}==marks
    for j,t in enumerate(order):
        if len(t)==2:
            near=order[max(0,j-1):j]+order[j+1:j+2]
            assert all(len(u)==4 and set(t)<=set(u) for u in near)
            if len(near)==2:
                assert {u[0] for u in near}=={A,B}
        elif j and len(order[j-1])==4:
            assert len(set(t)&set(order[j-1]))==3
    return width,order
