"""Exact path counts at prescribed ranks in a cyclic triple of equal chains."""
from fractions import Fraction
from math import comb


def free(m, r):
    return sum((-1)**(r-j)*comb(r,j)*(j+1)**m for j in range(r+1))


def pinned(m, r, h):
    """First of r runs starts at rank h; assign all other vertices to runs or unused."""
    return sum((-1)**(r-1-j)*comb(r-1,j)*(j+1)**(h-1)*(j+2)**(m-h)
               for j in range(r))


def compare(m, h, t):
    gained = -1  # omit the direct path
    lost = 0
    for r in range(1,m+1):
        gained += pinned(m,r,h)*pinned(m,r,m+1-t)*free(m,r-1)
        lost += pinned(m,r,t)*pinned(m,r,m+1-h)*free(m,r)
    return gained, lost


def control():
    from triangle_drift import cycle_counts
    for m in range(1,4):
        rows = [sum(1<<w for w in range(3*m) if
                    ((w//m-v//m)%3==1 or (w//m==v//m and w>v))) for v in range(3*m)]
        base = sum(cycle_counts(rows))
        for h in range(1,m+1):
            for t in range(1,m+1):
                a,b=h-1,m+t-1
                modified=rows.copy()
                modified[a]^=1<<b
                independent_lost=base-sum(cycle_counts(modified))
                modified[b]^=1<<a
                independent_gained=sum(cycle_counts(modified))-base+independent_lost
                assert compare(m,h,t)==(independent_gained,independent_lost)


if __name__=='__main__':
    control()
    print('chain_size gain_over_loss_at_ranks_3m/4_and_m/4')
    for m in (4,8,16,32,64,128):
        counts=compare(m,3*m//4,m//4)
        print(m,format(float(Fraction(*counts)),'.9f'))
