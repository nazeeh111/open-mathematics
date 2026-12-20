from functools import lru_cache
def ray(word):
    runs=['']
    turns=[]
    for c in word:
        if c in 'NS':
            runs[-1]+=c
        else:
            turns.append(c)
            runs.append('')
    runs=[r if i%2==0 else r[::-1] for i,r in enumerate(runs)]
    k=len(runs)
    events=[]
    for i,c in enumerate(turns):
        events.append((i%2==1, (i,i+1) if c=='E' else (i+1,i)))
    events.extend([(True,(0,)),(k%2==0,(k-1,))])
    @lru_cache(None)
    def visit(rem, state):
        if not rem:
            return state==()
        ids=tuple(r for r,j,b in state)
        def step(rem,l):
            if l:
                l=l[:-1]+((l[-1][0],l[-1][1],None),)
            return visit(rem,l)
        for idx in rem:
            birth,p=events[idx]
            todo=tuple(x for x in rem if x!=idx)
            if birth:
                # New run can only be inserted where the upper gap is open.
                for i in range(len(state)+1):
                    if step(todo,state[:i]+tuple((r,0,0) for r in p)+state[i:]):return True
            elif p[0] in ids:
                i=ids.index(p[0])
                if ids[i:i+len(p)]!=p:continue
                if all(j==len(runs[r]) and not b for r,j,b in state[i:i+len(p)]):
                    if step(todo,state[:i]+state[i+len(p):]):return True
        for i in range(len(state)-1,-1,-1):
            r,j,b=state[i]
            if b or j>=len(runs[r]):break
            c=runs[r][j]
            if i<len(state)-1 and c!=last:break
            last=c
            left=state[:i]
            if left:
                a,t,v=left[-1]
                left=left[:-1]+((a,t,None if v is None else v+(1 if c=='N' else -1)),)
            if step(rem,left+tuple((u,m+1,0) for u,m,_ in state[i:])):return True
        return False
    return visit(tuple(range(len(events))),())
