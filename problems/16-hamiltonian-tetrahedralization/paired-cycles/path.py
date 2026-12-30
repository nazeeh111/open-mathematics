"""Size-optimal open traversals. The geometry uses exact signs, including axial zeros."""
from itertools import combinations
from construct import A, B, det, side, shell

if not __debug__:
    raise RuntimeError("Run without -O.")


def cell(*a):
    return tuple(sorted(a))


def row(vertices, marks):
    """A path across the paired cones over a fan, starting in row A."""
    out = []
    h, g = A, B
    first = side(*vertices[:2])
    if first in marks:
        out.append(first)
    for i, j in zip(vertices[1:],vertices[2:]):
        out.append(cell(h,vertices[0],i,j))
        if side(i,j) in marks:
            out.append(side(i,j))
        out.append(cell(g,vertices[0],i,j))
        h,g = g,h
    return out


def outside(u, marks):
    """Run from a free end to the axial cell on the first and last sites."""
    out = []
    if len(u) == 2:
        if side(*u) in marks:
            out.append(side(*u))
    else:
        out = row(u, marks)
    out.append(cell(A,B,u[0],u[-1]))
    return out


def path(a,b,v,marked):
    n=len(v)
    assert n>=3
    marked = set(marked)
    assert marked<=set(range(n))
    marks = {side(i,(i+1)%n) for i in marked}
    assert all(det(a,v[i],v[j],v[k])>0>det(b,v[i],v[j],v[k])
               for i,j,k in combinations(range(n),3))
    assert all(det(a,b,v[i],v[(i+1)%n])>0 for i in range(n))
    indices = tuple(range(n))
    best = row(indices,marks)
    if (0,n-1) in marks:
        best.append((0,n-1))
    width = None
    for length in range(2,n):
        for start in indices:
            z=indices[start:]+indices[:start]+(start,)
            if any(side(i,j) in marks for i,j in zip(z[length:],z[length+1:])):
                continue
            for split in range(1,length):
                if not (det(a,b,v[start],v[z[split]])>0 and
                        det(a,b,v[z[split]],v[z[length]])>0):
                    continue
                # Use one of the pocket contacts to its axial cell.
                trial = outside(z[:split+1],marks)
                trial += [cell(A,B,i,j) for i,j in zip(z[length:],z[length+1:])][::-1]
                trial += outside(z[split:length+1],marks)[::-1]
                assert len(trial)==n+length-2+len(marks)
                if len(trial)<len(best):
                    best=trial
                width=length
                break
            if width is not None:
                break
        if width is not None:
            break
    assert len(set(best))==len(best)
    assert {e for e in best if len(e)==2}==marks
    for i,e in enumerate(best):
        if len(e)==2:
            nb=best[max(0,i-1):i]+best[i+1:i+2]
            assert all(len(t)==4 and set(e)<=set(t) for t in nb)
            if len(nb)==2:
                assert {nb[0][0],nb[1][0]}=={A,B}
        elif i and len(best[i-1])==4:
            assert len(set(e)&set(best[i-1]))==3
    assert len(best)-len(marks)==min(2*n-4,n+(width or n)-2)
    check_shell(a,b,v,best)
    return width,best


def check_shell(a,b,v,order):
    p = dict(enumerate(v)) | {A:a,B:b}
    faces = set()
    for t in order:
        if len(t)==2:
            continue
        assert len(t)==len(set(t))==4 and t==tuple(sorted(t))
        z=det(*(p[j] for j in t))
        assert z
        for j in range(4):
            f=t[:j]+t[j+1:]
            item=f,(-1)**j*((z>0)-(z<0))
            assert item not in faces
            faces.add(item)
    assert {(f,s) for f,s in faces if (f,-s) not in faces}==set(shell(len(v)).items())
