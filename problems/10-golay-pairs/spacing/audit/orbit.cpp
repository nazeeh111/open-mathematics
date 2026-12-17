// Separate check for the binary power filtration. C++17, __uint128_t.
#ifdef NDEBUG
#error Enable assertions
#endif
// Residue-orbit basis and mixed-radix Chebyshev norm arithmetic.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
using Solution = pair<unsigned,unsigned>;
constexpr int MaxN=170, MaxV=128, MaxL=16;
int first(U x) {assert(x); return __builtin_ctzll(x);}
int count(U x) {return __builtin_popcountll(x);}
U mask(int i) {assert(i>=0 && i<64); return (U(1)<<i)-1;}
int deg(int h,int a) {return (h*a+1)/2;}

struct Pair {
    U x[2][3]{};
    int bit(int r,int i) const {return (x[r][i/64]>>(i%64))&1;}
    void flip(int r,int i) {assert(0<=i && i<MaxN); x[r][i/64]^=U(1)<<(i%64);}
    void add(const Pair &v) {for(int r=0;r<2;r++) for(int b=0;b<3;b++) x[r][b]^=v.x[r][b];}
    int weight() const {int w=0; for(auto &r:x) for(U v:r) w+=count(v); return w;}
    bool ordinary(int n) const {
        for(int d=1;d<n;d++) {
            U v=0;
            for(const auto &r:x) for(int b=0;b+d/64<3;b++) {
                const int k=b+d/64,j=d%64;
                U shifted=r[k]>>j;
                if(j && k<2) shifted|=r[k+1]<<(64-j);
                v^=r[b]&shifted;
            }
            if(count(v)&1) return false;
        }
        return true;
    }
    void print(int n) const {
        for(int r=0;r<2;r++) {
            printf(" %c=","pq"[r]);
            for(int i=0;i<n;i++) if(bit(r,i)) printf("%d,",i);
        }
    }
};
struct Case {
    int n,h,d,T;
    bool odd;
    bool residue(int r,int j) const {return (T>>((j+h-d*r)%h))&1;}
    bool allowed(int r,int pos) const {
        return residue(r,pos%h) && (!r || pos>=(d?d:h));
    }
    unsigned parity(const Pair &v) const {
        unsigned w=0;
        for(int r=0;r<2;r++) for(int i=0;i<n;i++) if(v.bit(r,i))
            w^=1U<<((i+h-r*d)%h);
        return w;
    }
    // Direct mirror count, separate from the closed-form basis construction.
    int dimension() const {
        assert(allowed(0,0));
        int dim=0;
        for(int i=1;i<n/2;i++) {
            int choices=0;
            for(int r=0;r<2;r++) choices+=allowed(r,i)+allowed(r,n-1-i);
            if(!choices) return -1;
            dim+=choices-1;
        }
        return dim;
    }
    void check(const Pair &p,bool base) const {
        for(int r=0;r<2;r++) for(int i=0;i<n;i++) if(p.bit(r,i)) {
            assert(allowed(r,i));
            if(i==0 || i==n-1) assert(base && r==0 && i==0);
        }
        for(int i=0;i<n/2;i++) {
            int total=0;
            for(int r=0;r<2;r++) total+=p.bit(r,i)+p.bit(r,n-1-i);
            if(base) assert(total==1);
            else assert(!(total&1));
        }
    }
};
struct Dir {int grade; Pair p;};
struct Basis {
    Case g;
    Pair origin;
    vector<Dir> v;
    explicit Basis(Case c):g(c) {}
    // In characteristic two y^L(1+y)^a contains exactly L+k, k a submask of a.
    template<class Func> void add(int L,int grade,Func place) {
        Dir d{grade,{}};
        for(int k=grade;;k=(k-1)&grade) {
            place(d.p,L+k);
            if(!k) break;
        }
        v.push_back(d);
    }
    // A two-residue orbit has at most four streams read from the j end.
    // Use a p stream as carrier when possible. A missing carrier can only
    // occur at a single-choice boundary when only q streams are present.
    void two(int j,int j2,int K) {
        struct Stream {int r,rev,L,R;};
        vector<Stream> S;
        for(int r=0;r<2;r++) for(int rev=0;rev<2;rev++) {
            int res=rev?j2:j;
            if(!g.residue(r,res)) continue;
            int cut=!g.allowed(r,res);
            S.push_back({r,rev,max(int(j==0),rev?0:cut),K-1-(rev?cut:0)});
        }
        auto place=[&](Pair &p,int s,int k) {
            int i=j+g.h*k;
            p.flip(S[s].r,S[s].rev?g.n-1-i:i);
        };
        for(int k=(j==0); k<K; k++) {
            int carrier=-1,choices=0;
            for(int i=0;i<(int)S.size();i++) if(S[i].L<=k && k<=S[i].R) {
                if(carrier<0) carrier=i;
                choices++;
            }
            assert(choices>0 && (carrier==0 || choices==1));
            place(origin,carrier,k);
        }
        for(int s=1;s<(int)S.size();s++) {
            int L=max(S[0].L,S[s].L), R=min(S[0].R,S[s].R);
            for(int a=0;a<=R-L;a++)
                add(L,a,[&](Pair &p,int k) {place(p,0,k); place(p,s,k);});
        }
    }
    // A fixed residue is read against itself in reverse. The carrier's
    // symmetric changes have basis y^a(1+y)^(K-1-2a). A second stream
    // is changed together with the carrier at identical positions.
    void fixed(int j,int K) {
        assert(!(K&1));
        int carrier=!g.residue(0,j);
        assert(g.residue(carrier,j));
        auto pos=[&](int k){return j+g.h*k;};
        for(int k=(j==0);k<K/2;k++)
            origin.flip(carrier,pos(g.allowed(carrier,pos(k))?k:K-1-k));
        int L=(!j || !g.allowed(carrier,j));
        for(int a=L;a<K/2;a++)
            add(a,K-1-2*a,[&](Pair &p,int k){p.flip(carrier,pos(k));});
        if(!carrier && g.residue(1,j)) {
            L=(!j || !g.allowed(1,j));
            int R=K-1-(j==0);
            for(int a=0;a<=R-L;a++)
                add(L,a,[&](Pair &p,int k){p.flip(0,pos(k)); p.flip(1,pos(k));});
        }
    }
    void build(int dimension) {
        assert(dimension>=0 && dimension<MaxV);
        origin.flip(0,0);
        for(int j=0;j<g.h && j<g.n;j++) {
            int j2=(g.n-1-j)%g.h,K=(g.n-1-j)/g.h+1;
            if(j2==j) fixed(j,K);
            else if(j<j2) two(j,j2,K);
        }
        sort(v.begin(),v.end(),[](auto const &a,auto const &b){return a.grade<b.grade;});
        assert((int)v.size()==dimension);
        g.check(origin,true);
        // Audit leading Hasse moments for every vector independently.
        int prev=-1;
        unsigned piv[32]{};
        for(auto const &b:v) {
            if(prev!=b.grade) {prev=b.grade; memset(piv,0,sizeof(piv));}
            g.check(b.p,false);
            unsigned lead=0;
            for(int a=0;a<=b.grade;a++) {
                lead=0;
                for(int r=0;r<2;r++) for(int i=0;i<g.n;i++)
                    if(b.p.bit(r,i) && ((i/g.h)&a)==a)
                        lead^=1U<<(r*g.h+i%g.h);
                if(a<b.grade) assert(!lead);
            }
            while(lead && piv[first(lead)]) lead^=piv[first(lead)];
            assert(lead);
            piv[first(lead)]=lead;
        }
    }
};

// Write t=z+1/z, E_i=z^i+z^-i. E_0=0, E_1=t, E_{i+1}=tE_i+E_{i-1}.
// For h even the modulus in t is E_{h/2}^a. For h odd use
// (1+E_1+...+E_{(h-1)/2})^a t^ceil(a/2). Carry all remainder digits,
// including the automatically zero constant bit.
struct Norm {
    int n,h;
    vector<int> levels;
    Wide term[MaxN]{};
    Norm(int n_,int h_,int penult,bool sequential=false): n(n_),h(h_) {
        if(sequential) {
            for(int a=1;a<=2*penult;a++) levels.push_back(a);
        } else {
            levels.push_back(2*penult);
            for(int a=penult;;a=(a+1)/2) {
                levels.push_back(a);
                if(a==1) break;
            }
            reverse(levels.begin(),levels.end());
        }
        assert(deg(h,levels.back())<128 && h*levels.back()>=n);
        assert((int)levels.size()<=MaxL);
        using Poly=bitset<192>;
        Poly E[MaxN];
        E[1].set(1);
        for(int i=2;i<max(n,h+1);i++) E[i]=(E[i-1]<<1)^E[i-2];
        Poly B;
        if(h%2) {B.set(0); for(int i=1;i<=h/2;i++) B^=E[i];}
        else B=E[h/2];
        for(int i=1;i<n;i++) {
            Poly work=E[i];
            for(int a=1;a<=levels.back() && work.any();a++) {
                int offset=deg(h,a-1),width=deg(h,a)-offset;
                Poly f=B<<((h%2) && (a%2)),quo;
                assert(f[width]);
                for(int j=i-offset;j>=width;j--) if(work[j]) {
                    work^=f<<(j-width);
                    quo.set(j-width);
                }
                term[i]|=Wide(work.to_ullong())<<offset;
                work=quo;
            }
        }
    }
};
#ifndef WIDE_TEST
struct Stats {
    U cases=0,spaces=0,last=0,single=0,passes=0;
    U folds[MaxL]{};
    int dimLo=MaxV,dimHi=-1;
    void show(const Norm &N) const {
        printf(" cases=%llu spaces=%llu dims=%d..%d",cases,spaces,dimLo,dimHi);
        for(int i=0;i<(int)N.levels.size();i++) printf(" a%d=%llu",N.levels[i],folds[i]);
        printf(" last=%llu single=%llu binary=%llu",last,single,passes);
    }
};
struct Positions {
    int a[2][MaxN];
    int top[2]{};
    void fill(const Pair &p,int n) {
        for(int r=0;r<2;r++) for(int i=0;i<n;i++) if(p.bit(r,i))
            a[r][top[r]++]=i;
    }
};
struct Lift {
    Case g;
    const Norm &N;
    Stats &s;
    set<Solution> *solutions;
    Basis basis;
    int nv=0;
    int ends[MaxL]{};
    unsigned parity[MaxV],baseParity;
    Wide cross[MaxV][MaxV];
    Lift(Case c,const Norm &n,Stats &st,set<Solution> *out=nullptr):
        g(c),N(n),s(st),solutions(out),basis(c) {}
    Wide corr(const Positions &x,const Positions &y,bool self) const {
        Wide w=0;
        for(int r=0;r<2;r++) for(int i=0;i<x.top[r];i++)
            for(int j=0;j<(self?i:y.top[r]);j++)
                w^=N.term[abs(x.a[r][i]-y.a[r][j])];
        return w;
    }
    void leaf(Wide x) {
        s.last++;
        Pair p=basis.origin;
        while(x) {
            int i=U(x)?first(U(x)):64+first(U(x>>64));
            p.add(basis.v[i].p);
            x&=x-1;
        }
        if(p.weight()!=g.n/2) return;
        s.single++;
        if(!p.ordinary(g.n)) return;
        s.passes++;
        g.check(p,true);
        if(g.odd) assert(count(g.parity(p))==1);
        if(solutions) {
            bool ok=solutions->emplace((unsigned)p.x[0][0],(unsigned)p.x[1][0]).second;
            assert(ok);
        } else {
            printf("SURVIVOR n=%d h=%d T=%d d=%d",g.n,g.h,g.T,g.d);
            p.print(g.n);
            printf("\n"); fflush(stdout);
        }
    }
    // f is the full norm of the prefix, L the exact differences of f
    // under toggling each unused direction. Only the new digits need solving.
    void descend(int level,Wide x,Wide f,const Wide *L) {
        int start=ends[level-1],stop=ends[level],old=deg(g.h,N.levels[level-1]);
        U keep=mask(deg(g.h,N.levels[level])-old);
        U image[64]{},source[64],nullspace[64];
        int freeCount=0;
        assert(stop-start<64);
        for(int i=start;i<stop;i++) {
            U w=U(L[i]>>old)&keep, u=U(1)<<(i-start);
            while(w) {
                int k=first(w);
                if(!image[k]) {image[k]=w; source[k]=u; break;}
                w^=image[k]; u^=source[k];
            }
            if(!w) nullspace[freeCount++]=u;
        }
        U b=U(f>>old)&keep, choice=0;
        while(b) {
            int k=first(b);
            if(!image[k]) return;
            b^=image[k]; choice^=source[k];
        }
        for(U k=0;k<(U(1)<<freeCount);k++) {
            if(k) choice^=nullspace[first(k)];
            s.folds[level]++;
            extend(level,x,f,L,start,stop,choice);
        }
    }
    void extend(int level,Wide x,Wide f,const Wide *L,int start,int stop,U chosen) {
        x^=Wide(chosen)<<start;
        if(stop==nv) {leaf(x);return;}
        assert(level+1<(int)N.levels.size());
        if(!chosen) {descend(level+1,x,f,L); return;}
        Wide next[MaxV];
        int from=start+first(chosen);
        memcpy(next+from,L+from,(nv-from)*sizeof(Wide));
        while(chosen) {
            int i=start+first(chosen);
            f^=next[i];
            for(int j=i+1;j<nv;j++) next[j]^=cross[i][j];
            chosen&=chosen-1;
        }
        descend(level+1,x,f,next);
    }
    void solve() {
        s.cases++;
        nv=g.dimension();
        if(nv<0) return;
        s.spaces++;
        s.dimLo=min(s.dimLo,nv); s.dimHi=max(s.dimHi,nv);
        basis.build(nv);
        for(int level=0;level<(int)N.levels.size();level++)
            while(ends[level]<nv && basis.v[ends[level]].grade<N.levels[level])
                ends[level]++;
        assert(ends[N.levels.size()-1]==nv);
        Positions b[MaxV],base;
        base.fill(basis.origin,g.n);
        Wide L[MaxV],f=corr(base,base,true);
        baseParity=g.parity(basis.origin);
        for(int i=0;i<nv;i++) {
            const Pair &p=basis.v[i].p;
            b[i].fill(p,g.n);
            L[i]=corr(b[i],b[i],true)^corr(b[i],base,false);
            parity[i]=g.parity(p);
            if(basis.v[i].grade) assert(!parity[i]);
            for(int j=0;j<i;j++) cross[j][i]=corr(b[j],b[i],false);
        }
        int end=ends[0];
        assert(end<32);
        for(U bits=0;bits<(U(1)<<end);bits++) {
            Wide val=f;
            unsigned w=baseParity;
            for(int i=0;i<end;i++) if((bits>>i)&1) {
                val^=L[i]; w^=parity[i];
                for(int j=0;j<i;j++) if((bits>>j)&1) val^=cross[j][i];
            }
            if((g.odd && count(w)!=1) || (U(val)&mask(deg(g.h,1)))) continue;
            s.folds[0]++;
            extend(0,0,f,L,0,end,bits);
        }
    }
};

// Short controls enumerate one bit at each mirror, without using the lift.
void brute(int n,int j,unsigned p,unsigned q,set<Solution> &out) {
    if(j==n/2) {
        for(int d=1;d<n;d++) if(__builtin_parity((p&(p>>d))^(q&(q>>d)))) return;
        out.emplace(p,q);
        return;
    }
    for(int i:{j,n-1-j}) {
        brute(n,j+1,p|(1U<<i),q,out);
        brute(n,j+1,p,q|(1U<<i),out);
    }
}
bool signs(int n,Solution sol,int signBits,bool print) {
    int a[32]{},b[32]{},X[32],Y[32];
    int k=0;
    for(int i=0;i<n;i++) {
        if((sol.first>>i)&1) a[i]=((signBits>>k++)&1)?-1:1;
        if((sol.second>>i)&1) b[i]=((signBits>>k++)&1)?-1:1;
    }
    for(int i=0;i<n;i++) {
        int C=a[i]+b[n-1-i], E=b[i]-a[n-1-i];
        X[i]=C+E; Y[i]=C-E;
        assert(abs(X[i])==1 && abs(Y[i])==1);
    }
    for(int d=1;d<n;d++) {
        int v=0;
        for(int i=0;i+d<n;i++) v+=X[i]*X[i+d]+Y[i]*Y[i+d];
        if(v) return false;
    }
    if(print) {
        printf(" signed n=%d p=%u q=%u signbits=%d X=",n,sol.first,sol.second,signBits);
        for(int i=0;i<n;i++) putchar(X[i]>0?'+':'-');
        printf(" Y=");
        for(int i=0;i<n;i++) putchar(Y[i]>0?'+':'-');
        printf(" all integer lags zero\n");
    }
    return true;
}
bool allowedShort(Case c,Solution s) {
    unsigned odd=0;
    for(int i=0;i<c.n;i++) {
        if((s.first>>i)&1) {
            if(!((c.T>>(i%c.h))&1)) return false;
            odd^=1U<<(i%c.h);
        }
        if((s.second>>i)&1) {
            if(i<(c.d?c.d:c.h) || !((c.T>>((i-c.d)%c.h))&1)) return false;
            odd^=1U<<((i-c.d)%c.h);
        }
    }
    return !c.odd || count(odd)==1;
}
void controls() {
    for(int n:{2,6,10,14,18,22,26}) {
        set<Solution> ordinary;
        brute(n,1,1,0,ordinary);
        if(n==10) {
            Solution given{65,146};
            assert(ordinary.count(given));
            bool ok=signs(n,given,16,true); assert(ok);
        }
        if(n==2 || n==26) {
            bool found=false;
            for(auto s:ordinary) {
                for(int i=0;i<(1<<(n/2));i+=2) if(signs(n,s,i,false)) {
                    signs(n,s,i,true); found=true; break;
                }
                if(found) break;
            }
            assert(found);
        }
        U calls=0,total=0;
        for(int h=2;h<=8;h++) for(int seq:{0,1}) {
            Norm N(n,h,(n+2*h-1)/(2*h),seq);
            for(int T=1;T<(1<<h);T+=2) if(count(T)<=4)
                for(int d=0;d<h;d++) for(int odd=0;odd<=1;odd++) {
                    Case c{n,h,d,T,bool(odd)};
                    set<Solution> expected,observed;
                    for(auto s:ordinary) if(allowedShort(c,s)) expected.insert(s);
                    Stats st;
                    Lift(c,N,st,&observed).solve();
                    if(observed!=expected) {
                        printf("FAIL n=%d h=%d d=%d T=%d odd=%d sequential=%d actual=%zu expected=%zu\n",
                            n,h,d,T,odd,seq,observed.size(),expected.size());
                        abort();
                    }
                    calls++; total+=observed.size();
                }
        }
        printf("control n=%d assignments=%llu ordinary=%zu matched_cases=%llu solution_occurrences=%llu\n",
               n,U(1)<<(n-2),ordinary.size(),calls,total);
    }
}
int main(int argc,char **argv) {
    setbuf(stdout,nullptr);
    if(argc==1) {controls(); return 0;}
    assert(argc==4 || argc==5);
    int n=atoi(argv[1]),h=atoi(argv[2]),size=atoi(argv[3]);
    assert(n>=2 && n<=170 && n%4==2 && h>=2 && h<=16 && size>=1 && size<=4);
    int penult=(n+2*h-1)/(2*h);
    bool odd=false,skipEven=false;
    if(n==170) {
        assert(((h==6||h==7) && size==3) || (h>=7 && size==4));
        if(size==4||h==6) penult++;
        odd=(h==7 && size==4);
        skipEven=h==8;
    }
    const Norm N(n,h,penult);
    Stats totals;
    clock_t started=clock();
    for(int T=1;T<(1<<h);T+=2) if(count(T)==size && !(skipEven && T==85))
        for(int d=0;d<h;d++) if(gcd(d,h)<=2) {
            if(n==170&&h==6&&(((T|(T>>3))&7)!=7 || T==21)) continue;
            Case g{n,h,d,T,odd};
            Stats before=totals;
            Lift(g,N,totals).solve();
            if(argc==5) {
                printf("case %d %d %d %d %d %d",n,h,size,T,d,g.dimension());
                for(int i=0;i<(int)N.levels.size();i++) printf(" %llu",totals.folds[i]-before.folds[i]);
                printf(" %llu %llu %llu\n",totals.last-before.last,totals.single-before.single,
                       totals.passes-before.passes);
            }
        }
    printf("n=%d h=%d size=%d oddmask=%d",n,h,size,odd);
    totals.show(N);
    printf(" CPU=%.3f\n",double(clock()-started)/CLOCKS_PER_SEC);
}


#endif
