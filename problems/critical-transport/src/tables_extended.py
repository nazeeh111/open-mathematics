from tables import loops,tensors,triangle,read,key
if __name__=='__main__':
    loops({key(r):{k:float(r[k]) for k in ('R1','Rw')} for r in read('comparison')})
    tensors();triangle()
