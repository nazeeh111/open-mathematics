#!/usr/bin/env python3
"""Reconstruct the two rows and check every phase and explicit words."""
from array import array
from collections import Counter, defaultdict
from math import ceil, log
import json


class Table:
    def __init__(self, p):
        self.p = p
        m = self.m = 64*p**3
        D = self.D = 8*m
        self.G, self.X, self.Y = 1, 1+D, 1+2*D
        self.M, self.A = m+p, 4*m+9*p*p
        self.R = 9*p*p
        self.B, self.E = 4*m, 11*m//2
        self.n = 1+3*D
        self.s = m//(4*p)
        self.L = self.E-(self.R+1)*p
        self.a, self.b = array('I', [self.G]), array('I', [0])
        assert self.A+m < self.L
        for i in range(D):
            self.a.append(self.Y if i==self.B else self.X if 3*m<=i<self.B else 0)
        for base in [self.G, self.X, self.Y]:
            self.b.extend(base+(i+1)%D for i in range(D))
        self.skips = []
        # Increment labels directly instead of calling the floor formulas.
        self.tape(self.X,self.M,self.B,p,3*m,self.s,9*p)
        self.tape(self.Y,self.A,self.E,self.R,self.L,p,3*self.R)
        assert len(self.a)==len(self.b)==self.n
        assert set(self.a)=={0,1}|set(range(self.X,self.X+self.M))|set(range(self.Y,self.Y+self.A))

    def tape(self,base,width,gap,size,start,space,jumps):
        h = label = 0
        for i in range(self.D):
            if gap<=i<gap+size:
                self.a.append(0 if base==self.X else self.X+self.skips[(i-gap)//self.p])
                continue
            if start<h<=start+space*jumps and (h-start)%space==0:
                if base==self.X:
                    self.skips.append(label%width)
                label += 1
            self.a.append(base+label%width)
            h += 1
            label += 1
        assert h==self.D-size and label==h+jumps and label%width==0
        assert label//width==(8 if base==self.X else 2)

    def H(self,x,u):
        if x==0: return self.a[0]
        base = self.G if x<self.X else self.X if x<self.Y else self.Y
        return self.a[base+(x-base+u)%self.D]

    def image(self,states,u):
        return {self.H(x,u) for x in states}

    def rotation(self,u):
        j,r = divmod(u,self.m-1)
        return [self.m-1]*j+([r] if r else [])

    def window(self,base,W,gap,size):
        # Reconstruct lifts from the raw row by positive differences.
        p,D = self.p,self.D
        lifted = array('i')
        pos = array('i',[0])
        prev = None
        last_jump = -p
        for i in range(D+W):
            y = self.a[base+i%D]
            if base<=y<base+W:
                if prev is None: assert y==base
                else:
                    diff = (y-prev)%W
                    assert diff in [1,2]
                    if diff==2:
                        assert len(lifted)-last_jump>=p
                        last_jump = len(lifted)
                lifted.append(0 if prev is None else lifted[-1]+diff)
                prev=y
            else:
                assert gap<=i%D<gap+size
            pos.append(len(lifted))
        assert lifted[-1]==(9 if base==self.X else 3)*W-1
        peak = count = 0
        minspan = D
        active = set(self.skips) if base==self.X else None
        occ = array('i',[1])*W
        miss = bad = 0
        for u in range(D):
            left,right = pos[u],pos[u+W]
            assert right-left>=W-size
            span = lifted[right-1]-lifted[left]
            minspan=min(span,minspan)
            assert span>=W-1
            if u<self.m:
                assert right-left==W and span==W-1 and lifted[left]==u
            if active is not None:
                assert bad==0
                if miss:
                    assert u<=self.E and self.E+self.R<=u+self.A
            if miss:
                count+=1
                peak=max(peak,miss)
            for idx,change in [(u,-1),(u+W,1)]:
                y = self.a[base+idx%D]-base
                if not 0<=y<W: continue
                before = occ[y]
                occ[y]+=change
                delta = int(occ[y]==0)-int(before==0)
                miss+=delta
                if active is not None and y not in active: bad+=delta
        assert miss==bad==0
        return dict(windows=D, deficient=count, most_missing=peak, min_span=minspan)

    def structure(self):
        for base in [self.G,self.X,self.Y]:
            x=base
            for j in range(self.D):
                assert x==base+j
                x=self.b[x]
            assert x==base
        assert self.b[0]==0 and self.a[0]==self.G and self.a[self.G]==0
        assert self.a[self.G+3*self.m]==self.X and self.a[self.G+self.B]==self.Y
        assert self.a[self.X+self.B]==0 and self.X<=self.a[self.Y+self.E]<self.X+self.M
        # Clear one ring at a time. The other lower rings are replaced
        # by their entire gate lists when we pass to the next stage.
        total = 1
        lengths = []
        for base,W,gate in [(self.Y,self.A,self.E),(self.X,self.M,self.B+1)]:
            if base==self.Y:
                assert self.H(self.G,gate)<base
            else:
                assert self.H(self.G,gate)==0
            assert self.H(0,gate)<base
            assert self.H(base,gate)<base
            f = array('i',[self.H(base+i,gate)-base for i in range(W)])
            assert max(f)<W
            # Apply W copies by squaring the partial map on this ring.
            live=set(range(W))
            t=W
            power=f
            while t:
                if t&1: live={power[x] for x in live if power[x]>=0}
                t>>=1
                if t:power=array('i',[power[y] if y>=0 else -1 for y in power])
            total+=W*(gate+1)
            extra=0
            while live:
                old=len(live)
                u=(-min(live))%W
                live={y for x in live if (y:=f[(x+u)%W])>=0}
                assert len(live)<old
                total+=u+len(self.rotation(u))+gate+1
                extra+=1
            lengths.append([W,extra])
        assert self.image(self.image({0,1},self.B-1),self.B+1)=={0}
        return dict(length=total+2*self.B+2,passes=lengths)

    def witness(self):
        m,B,p = self.m,self.B,self.p
        x=self.s-3*p
        a=3*m
        end=B-x
        R=set(self.a)
        T={y for y in R if self.H(y,end)==0}
        assert T==set(range(self.X+x,self.X+x+p))
        seq=[end]
        counts=[len(T)]
        # Track every Y contribution with its originating X loss.
        inv=defaultdict(list)
        for y in R: inv[self.H(y,a)].append(y)
        assert self.skips[0]==x
        labels={}
        for j in range(p):
            assert self.X+x in T and len(inv[self.X+x])==p
            new={}
            for y in T:
                for v in inv[y]:
                    if v>=self.Y:
                        source=(j if y==self.X+x else labels[y])
                        z=self.Y+(v-self.Y-3*p)%self.A
                        assert z not in new
                        new[z]=source
            U={v for y in T for v in inv[y]}
            assert not U.intersection({0,1})
            T={y for y in R if self.H(y,3*p) in U}
            assert T==set(range(self.X+x,self.X+x+p-j-1))|set(new)
            assert set(new.values())<=set(range(j+1))
            assert sum(v==j for v in new.values())==p
            labels=new
            seq.extend([a,3*p])
            counts.append(len(T))
        # At a fixed window, exact integer averaging over all rotations.
        W=self.A
        pre=[len(inv[self.Y+i]) for i in range(W)]
        defect=[(i,1-t) for i,t in enumerate(pre) if t!=1]
        assert sum(t for i,t in defect)==self.R
        steps=0
        while T:
            diff=Counter()
            for y in T:
                for i,t in defect: diff[(y-self.Y-i)%W]+=t
            r=min(diff,key=lambda u:(-diff[u],u))
            assert diff[r]*W>=self.R*len(T)
            new={v:labels[y] for y in T for v in inv[self.Y+(y-self.Y-r)%W]}
            assert all(self.Y<=v<self.Y+W for v in new)
            assert len(new)==len(T)-diff[r]
            labels=new
            T=set(new)
            counts.append(len(T))
            seq.extend(self.rotation(r)[::-1]+[a])
            steps+=1
        assert steps<2+W/self.R*log(W)
        S=R
        for u in reversed(seq): S=self.image(S,u)
        assert 0 not in S
        return dict(length=1+sum(u+1 for u in seq),peak=max(counts),
                    counts_to_exit_X=counts[:p+1],extra_rounds=steps,
                    last_size=len(S),count_sum=sum(counts))


def check(p):
    t=Table(p)
    return dict(p=p,states=t.n,X=t.window(t.X,t.M,t.B,p),Y=t.window(t.Y,t.A,t.E,t.R),
                reset=t.structure(),avoider=t.witness())


if __name__=='__main__':
    assert __debug__
    print(json.dumps([check(p) for p in [2,3,4,6,8]],indent=2,sort_keys=True))
