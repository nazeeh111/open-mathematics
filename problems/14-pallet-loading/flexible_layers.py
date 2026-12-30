"""Lift 52 bands into 7m+3 layers, using at most 250 boxes.

decide returns a packing certificate, False for a proved exclusion,
or None when undecided. Verify a supplied certificate against the
original five inputs before querying certificate.tile(index), starting at 1.
"""

import crossing_times as times
from layer_extension import Certificate, Grid, Panel, Stair, verify as verify_boxes


_WORD = "AABCBADEFBGHIJAKLMNBAAOHHJEBBPLLHCFAQLERBSHMJTLHNHLL"
_EVENTS = (15, 12, 11, 30, 9, 28, 27, 7, 26, 45, 25, 24, 43, 22, 41, 40, 37)
_SWITCHES = {
    "A": (0, 37),
    "B": (0, 22, 37),
    "C": (0, 7, 22),
    "D": (1, 7, 26, 22, 40),
    "E": (0, 11, 26),
    "F": (0, 25, 40),
    "G": (1, 11, 30, 25, 24, 22, 41),
    "H": (0, 15, 30),
    "I": (0, 9, 24),
    "J": (0, 26, 41),
    "K": (1, 9, 27, 26, 45),
    "L": (1, 15),
    "M": (0, 12, 27),
    "N": (0, 30, 45),
    "O": (1, 12, 30, 22, 41),
    "P": (1, 11, 30, 22, 40),
    "Q": (1, 7, 26, 25, 43),
    "R": (0, 28, 43),
    "S": (1, 11, 30, 28, 27, 22, 41),
    "T": (1, 12, 30, 26, 45),
}
# One digit per internal cut of a band. The wall digits are 0 and 7.
_DIGITS = (
    "4 4 04 004 044 047 04477 0477 0477 0437 044337 0437 0037 "
    "0037 0037 003377 0377 0377 0377 0337 0337 0337 03377 0377 0377 0077 "
    "0007 0047 0047 00447 0447 0447 0447 0047 0047 0047 004477 0477 0477 "
    "0477 0437 044337 0437 0037 0037 00337 037 037 007 00 0 0 "
).split()


def _bands():
    """Rows of (rank, tall, left, right), with cuts (level, offset, j, code)."""
    initial = 0
    delta = {h:0 for h in _EVENTS}
    for letter,digits in zip(_WORD,_DIGITS):
        tall,*events = _SWITCHES[letter]
        rank = initial
        initial += tall
        phase = 0
        left = (0,0,0,0)
        runs = []
        for h in _EVENTS:
            if not delta[h] and h not in events:
                continue
            level = (h+14)//15
            j = h-phase if tall else phase
            right = (level,15*level-h,j,int(digits[len(runs)]))
            runs.append((rank,tall,left,right))
            left = right
            rank -= delta[h]
            if h in events:
                delta[h] += 2*tall-1
                phase = h-phase
                tall = 1-tall
        runs.append((rank,tall,left,(4,8,15,7)))
        yield runs


def _build(plan, m):
    W,H,a,b,d,e,m0,n0,Z,R,T,scale,flip,_ = plan
    P,Y = a*b-15*d*Z, d*Z
    J = min(m,Y//P)
    delay = {0:0,3:3*m,4:3*m+J,7:7*m}

    def coordinate(cut):
        ell,f,j,k = cut
        return (ell+delay[k])*P+f*Y-j*d

    boxes = []
    bottom = 0
    for runs in _bands():
        extra = sum(delay[right[3]]-delay[left[3]]
                    for _,tall,left,right in runs if tall)
        for rank,tall,left,right in runs:
            x = coordinate(left)
            y = bottom + rank*e
            width = coordinate(right)-x
            if tall and extra:
                if width != (extra+1)*P-15*d:
                    raise ArithmeticError("wrong staircase span")
                boxes.append(Stair(x*scale,y*scale,a*scale,b*scale,
                                   m0,n0,P*scale,15*d*scale,extra+1))
                continue
            dx,dy,rows = (b,a,m0) if tall else (a,b,(extra+1)*n0)
            cols,rem = divmod(width,dx)
            if rem or cols < 0:
                raise ArithmeticError("invalid grid span")
            if cols:
                boxes.append(Grid(x*scale,y*scale,dx*scale,dy*scale,cols,rows))
        bottom += (extra+1)*n0*b
    if bottom+15*e != H:
        raise ArithmeticError("wrong total height")
    return Certificate(flip,(Panel(H*scale,1,tuple(boxes)),))


def verify(A,B,a,b,n,certificate):
    """Check either a geometric record or the earlier translated certificate."""
    if type(certificate) is times.Certificate:
        return times.verify(A,B,a,b,n,certificate)
    return verify_boxes(A,B,a,b,n,certificate)


def decide(A,B,a,b,n,*,fractional=False):
    """Use the 250 boxes when q=7m+3. Otherwise apply the time tests at R=15,z=8."""
    if not times._inputs(A,B,a,b,n) or type(fractional) is not bool:
        raise ValueError("five positive integers and optional Boolean required")
    matched = False
    for p,strict in times._plans(A,B,a,b,n):
        if p.R != 15 or p.T%15 != 7:
            continue
        matched = True
        m,remainder = divmod(p.T-37,105)
        if remainder or m < 0:
            continue
        if (4*m+1)*(p.a*p.b-15*p.d*p.Z) < 4*p.d*p.Z:
            if strict or not fractional:
                return False
            continue
        certificate = _build(p,m)
        if not verify(A,B,a,b,n,certificate):
            raise ArithmeticError("certificate failed geometry checks")
        return certificate
    if matched:
        return times.decide(A,B,a,b,n,fractional=fractional)
    return None
