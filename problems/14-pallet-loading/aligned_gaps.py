"""Rings forced by two aligned vacancy tables. See diagonal-packets.tex."""
from math import gcd
from bisect import bisect_right
from itertools import accumulate

from diagonal_packets import Panel, check_panels, require


def decompose(d, a, b):
    j = d*pow(b, -1, a) % a
    require(d >= j*b)
    return d - j*b, j*b


def ring(W, H, a, b, r, s):
    """Reduced lengths. None means no aligned solution. Other supports can exist
    at a tie or beyond it. Reject invalid dimensions or residues, including
    requests with no positive integral target.
    """
    require(all(type(x) is int and x > 0 for x in (W,H,a,b,r,s)))
    require(min(a,b) >= 3 and gcd(a,b) == 1 and max(r,s) < min(a,b))
    P = a*b
    require(W*H > r*s and (W*H-r*s) % P == 0)
    choices = [[z for z in (1,-1) if (W+z*r) % d == (H+z*s) % d == 0]
               for d in (a,b)]
    require(all(choices), "not aligned residues")
    for eta in choices[0]:
        for theta in choices[1]:
            if eta == theta:
                if W < 2*P - eta*r or H < 2*P - eta*s:
                    continue
                L,B = (P-r,P-s) if eta == 1 else (P,P)
            else:
                F = b * (-eta*r*pow(b,-1,a) % a)
                G = a * (-theta*s*pow(a,-1,b) % b)
                if W < 2*F + eta*r or H < 2*G - eta*s:
                    continue
                L,B = (F,G-s) if eta == 1 else (F-r,G)
            R,T = W-L-r,H-B-s
            result = []

            def rect(x,y,w,h,u,v):
                if w*h:
                    result.append(Panel(x,y,w,h,u,v))
            for x,y,w,h in ((0,0,L,B+s),(0,B+s,L+r,T),
                            (L+r,B,R,T+s),(L,0,R+r,B)):
                if w % a == h % b == 0:
                    rect(x,y,w,h,a,b)
                elif w % b == h % a == 0:
                    rect(x,y,w,h,b,a)
                elif w % P == 0:
                    u,v = decompose(h,a,b)
                    rect(x,y,w,u,b,a)
                    rect(x,y+u,w,v,a,b)
                else:
                    require(h % P == 0)
                    u,v = decompose(w,a,b)
                    rect(x,y,u,h,a,b)
                    rect(x+u,y,v,h,b,a)
            check_panels(W,H,a,b,result)
            require(all(t.x+t.dx <= L or L+r <= t.x or t.y+t.dy <= B or B+s <= t.y
                        for t in result))
            require(sum(t.count for t in result)*P + r*s == W*H)
            return result
    return None


class Ring:
    """Check a proposed r by s vacancy in reduced units against original input.
    Rejection rules out the area floor under strict aligned support and a
    matching target only. It is not a negative test for smaller requests.
    """
    def __init__(self, A,B,a,b,n,r,s):
        require(all(type(x) is int and x > 0 for x in (A,B,a,b,n)))
        self.scale = g = gcd(a,b)
        self.panels = ring(A//g,B//g,a//g,b//g,r,s)
        require(self.panels is not None, "aligned construction unavailable")
        self.ends = list(accumulate(t.count for t in self.panels))
        self.capacity = self.ends[-1]
        require(n <= self.capacity, "too many tiles for this ring")
        self.n = n

    def tile(self,k):
        if type(k) is not int or not 0 <= k < self.n:
            raise IndexError(k)
        i = bisect_right(self.ends,k)
        return tuple(self.scale*x for x in self.panels[i].tile(k-(self.ends[i-1] if i else 0)))


def tied_ring(A,B,a,b,n):
    """Return the alternative aligned support at t=min(a,b)-1, if available.
    On rejection the crossed support must still be tested independently.
    """
    require(all(type(x) is int and x > 0 for x in (A,B,a,b,n)))
    g = gcd(a,b)
    t = min(a,b)//g - 1
    return Ring(A,B,a,b,n,*((t,1) if a < b else (1,t)))
