"""Four-element field operations for the 32-point coset representation."""
from sylow import MUL
def columns(z):
    return (z&3)|((z>>2)&12), ((z>>2)&3)|((z>>4)&12)
def trace_pair(a,b):
    d=MUL[a&3][b>>2]^MUL[a>>2][b&3]
    # absolute trace of omega*d; Tr(omega)=1
    return MUL[2][d]>>1
def vec_act(h,u):
    return (MUL[h&3][u&3]^MUL[h>>2&3][u>>2]) | ((MUL[h>>4&3][u&3]^MUL[h>>6][u>>2])<<2)
