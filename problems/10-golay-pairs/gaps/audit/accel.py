import audit
import ctypes

solve=ctypes.CDLL('./linear.so').project
solve.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_int]
solve.restype=ctypes.c_int
def matrix(words,S):
    m=S.bit_length()
    size=8*(m//64+1)
    packed=bytearray(b''.join(row.to_bytes(size,'little') for row in words))
    n=len(packed)//size
    packed.extend(S.to_bytes(size,'little'))
    rows=ctypes.create_string_buffer((1+m)*size)
    d=solve((ctypes.c_char*len(packed)).from_buffer(packed),rows,m,n,size//8)
    if d<0: return None
    return [int.from_bytes(rows[j*size:(j+1)*size],'little') for j in range(d)]
if __name__=='__main__':
    for m in range(2,40):
        for b in range(1,min(1<<(m-1),32)):
            S=audit.agreement(m,b)
            assert matrix(audit.constraints(S),S)==audit.linear(audit.constraints(S),S)
            for U in audit.colors(S):
                assert matrix(audit.sign_rows(U,S^U),S)==audit.along(U,S^U)
    audit.linear=matrix
    audit.prepare()
