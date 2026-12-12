"""A two-step reorientation along paths in one column of a product code."""
from mix import Atlas, mask, turn, check
from verify import ball

PATHS=[(4092,6494,6110,3716),(15643,15685,13677,14027)]
class Switch(Atlas):
    def diff(self,x,cuts,budget=500):
        choices=[x]
        for y in cuts:
            new=[]
            for u in choices:
                _,d=self.split(u,y,False)
                new.extend(d)
            if not new or len(new)>budget:return []
            choices=new
        return choices

    def alter(self,rows,j,a,b,c,d):
        # a-b-c-d is induced.  a has both parities, b,c,d odd only.
        assert [mask(turn(x)) for x in (a,b,c,d)]==[3,2,2,2]
        for l,x in enumerate([a,b,c,d]):
            for h,y in enumerate([a,b,c,d]):
                assert bool(ball(x)&(1<<y))==(abs(l-h)<=1)
        keys=[w[j] for w in rows]
        boxes=[w[:j]+w[j+1:] for w in rows]
        def group(m):
            return [i for i,f in enumerate(keys) if self.cover[f]&m]
        wi=group(1<<a)
        vi=group(1<<c)
        hard=group(ball(b)&~(ball(a)|(1<<c)))
        stop=group(ball(d)&~ball(c))
        if not wi or not vi:return rows,0
        def graph(first,second):
            t=self.cross([boxes[i] for i in first],[boxes[i] for i in second])
            return {i:[second[j] for j in s] for i,s in zip(first,t)}
        vw=graph(wi,vi)
        vw_hard=graph(wi,hard)
        vd=graph(vi,stop)
        locked={}
        for v in vi:
            # The portions of c-contexts that have a neighbour blocking c->d.
            lk=[]
            for e in vd[v]:
                part=tuple(self.add(self.cover[f]&self.halo[g])
                            for f,g in zip(boxes[v],boxes[e]))
                if part==boxes[v]:
                    lk=[part]
                    break
                lk.append(part)
            locked[v]=lk
        selected={}
        forced={}
        gain=0
        for i in wi:
            if not self.weight(boxes[i])[0]:continue
            cuts=[boxes[h] for h in vw_hard[i]]
            for v in vw[i]:cuts.extend(locked[v])
            for part in self.diff(boxes[i],cuts):
                inc=self.weight(part+(self.add(1<<b),))[1]
                if not inc:continue
                gain+=inc
                selected.setdefault(i,[]).append(part)
                for v in vw[i]:
                    if all(self.cover[f]&self.halo[g] for f,g in zip(boxes[v],part)):
                        forced.setdefault(v,[]).append(part)
        if not gain:return rows,0
        if selected.keys() & forced.keys():return rows,0
        results=[]
        for i,u in enumerate(rows):
            if i not in selected and i not in forced:
                results.append(u)
                continue
            x,y=(a,b) if i in selected else (c,d)
            target=self.add((self.cover[u[j]]^(1<<x))|(1<<y))
            choices=[boxes[i]]
            for f in (selected.get(i) or forced[i]):
                new=[]
                for p in choices:
                    cap,diff=self.split(p,f,i in selected)
                    if cap:
                        results.append(cap[:j]+(target,)+cap[j:])
                    new.extend(diff)
                choices=new
            results.extend(p[:j]+(u[j],)+p[j:] for p in choices)
        result=self.coalesce(results)
        z,t=self.counts(rows)
        check(self.counts(result)==(z,t+gain),'bad change')
        return result,gain
