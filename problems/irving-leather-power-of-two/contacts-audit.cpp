// Replay for contacts-local.cpp and the mixed terms in contacts-check.py.
// C++17, with assertions enabled. This file uses neither implementation.
#ifdef NDEBUG
#error Assertions are part of the replay
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <set>
#include <vector>
using namespace std;

namespace local {
using Tuple = array<int,8>;
using Counts = array<int,13>;
Counts counts{};
int full, initial, chain, n;
int bound[5]{};

// A contact operates on a pair of couples of men, with four men in all.
// Use the actual sets of four men as supports, ignoring position labels.
struct State {
    Tuple mate{}, wife{}, used{};
    State() {
        for (int m=0;m<8;++m) {
            mate[m]=m^1;
            wife[m]=m;
            used[m]=3<<(m/2*2);
        }
    }
    // Apply the cycles of an arbitrary donor permutation of four men.
    bool apply(const array<int,4>& p, const array<int,4>& perm) {
        Tuple old=wife;
        for (int j=0;j<4;++j) {
            int m=p[j], w=old[p[perm[j]]];
            if (used[m]&(1<<w)) return false;
            wife[m]=w;
            used[m]|=1<<w;
        }
        return true;
    }
};
struct History {
    int first=0, firstCount=0, otherCount=0, last=0;
    int prev=0, prevDisjoint=0;
    bool mixed=false, consecutive=true;
    void append(int mask,int k) {
        if (!first) first=mask;
        if (mask!=first && (mask&first)) mixed=true;
        if (mixed) {
            if (last && !(last&mask)) consecutive=false;
            last=mask;
        } else if (mask==first) firstCount+=k;
        else otherCount+=k;
        // A final contact has a second maximal contact iff the last
        // earlier contact on any of the other four men uses none of its men.
        if (prev!=mask) prevDisjoint=(prev && !(prev&mask));
        prev=mask;
    }
};
void visit(const State& st,History h,int depth) {
    assert(depth <= n/2*(n/2-1));
    counts[depth]++;
    if (n==6) assert(depth<=4);
    if (depth==12) {++full;assert(h.prevDisjoint);}
    if (h.otherCount) {
        ++initial;
        assert(n==8 && h.firstCount<=2 && h.otherCount<=2);
        if (h.consecutive) {
            ++chain;
            int r=h.firstCount+h.otherCount;
            bound[r]=max(bound[r],depth-r);
            assert(depth<=6);
        }
    }
    for (int a=0;a<n;++a) if (a<st.mate[a])
    for (int b=a+1;b<n;++b) if (b<st.mate[b]) {
        array<int,4> p{a,st.mate[a],b,st.mate[b]};
        int mask=(1<<a)|(1<<b)|(1<<p[1])|(1<<p[3]);
        for (int i=2;i<=3;++i) for (int j=0;j<=1;++j) {
            // Two bijections, chosen independently, give either two
            // transpositions or one four-cycle. Execute the cycle first.
            array<int,4> perm{i,5-i,j,1-j};
            State t=st;
            if (!t.apply(p,perm)) continue;
            int k=1;
            if (perm[perm[0]]==0) {
                for(int u=0;u<4;++u) t.mate[p[u]]=p[perm[u]];
            } else {
                if (!t.apply(p,{1,0,3,2})) continue;
                k=2;
            }
            History next=h;
            next.append(mask,k);
            visit(t,next,depth+k);
        }
    }
}
void check(int m,Counts expected) {
    counts.fill(0);
    n=2*m;
    int factor=m*(m-1); // choose two positions and either orientation
    visit(State{},History{},0);
    assert(counts[0]==1);
    printf("all first moves on %d positions",m);
    for(int i=1;i<=factor;++i) {
        printf(" %d",counts[i]);
        assert(counts[i]==expected[i]*factor);
    }
    puts("");
    if(m==4) {
        assert(full==factor*152576 && initial==factor*594122 && chain==factor*1354);
        assert(bound[2]==4 && bound[3]==3 && bound[4]==2);
        printf("full %d two initial %d chain %d\n",full,initial,chain);
    }
}
}

namespace mixed {
using Counts=array<int,6>;
const int A[]={0,0,0,1,1,2}, B[]={1,2,3,2,3,3};
int mark[4];
Counts mass;
int H(int x,int y) {return 16-(8-x)*(8-y);}

// Assign each of the eight individual positions to an incident group
// or leave it free. Every feasible group then gets its full range of counts.
void fill(set<Counts>& out,Counts& vec,const Counts& limit,int i) {
    if(i==6) {out.insert(vec);return;}
    for(int j=limit[i]?1:0;j<=limit[i];++j) {
        vec[i]=j;
        fill(out,vec,limit,i+1);
    }
}
vector<Counts> make(int cap) {
    set<Counts> out;
    for(int z=0;z<65536;++z) {
        // The value equal to a position's own unit denotes unused.
        int used[4][4]{};
        for(int j=0;j<8;++j) ++used[j/2][z>>(2*j)&3];
        Counts limit{},vec{};
        bool possible=true;
        for(int i=0;i<6;++i) {
            int a=A[i], b=B[i], x=used[a][b], y=used[b][a];
            if((x==0)!=(y==0)) {possible=false;break;}
            if(x+y==0) continue;
            int maxval=min(2,cap-mass[i]);
            if(x+y==4) maxval=cap-mass[i];
            if(x+y==3 && mark[x>y?a:b]==1) maxval=min(3,cap-mass[i]);
            limit[i]=maxval;
        }
        if(possible) fill(out,vec,limit,0);
    }
    return {out.begin(),out.end()};
}
void check(int r,int nv,int nf,int expected) {
    // Use the opposite ordering of multiplicities.
    for(int i=0;i<4;++i) mark[i]=1+(i>=8-r);
    int base=-100;
    for(int i=0;i<6;++i) mass[i]=mark[A[i]]+mark[B[i]];
    for(int i=3;i<6;++i) base=max(base,H(mass[i],mass[5-i]));
    auto V=make(12),F=make(6);
    assert(int(V.size())==nv && int(F.size())==nf);
    int accepted=0;
    for(auto v:V) {
        int psi=-100;
        for(int i=3;i<6;++i) psi=max(psi,H(mass[i]+v[i],mass[5-i]+v[5-i]));
        for(auto f:F) {
            bool valid=true;
            for(int i=0;i<6;i++) {
                int u=v[i]+mass[i]+f[i];
                if(u>12 || (u==12 && f[i])) valid=false;
            }
            if(!valid) continue;
            ++accepted;
            int L=inner_product(f.begin(),f.end(),v.rbegin(),0);
            assert(4*L+7*base<=7*psi);
            assert(4*L<=7*max(psi,0)+12*min(6,accumulate(f.begin(),f.end(),0)));
        }
    }
    assert(accepted==expected);
    printf("positions assigned separately %d %zu %zu %d\n",r,V.size(),F.size(),accepted);
}
}
int main() {
    mixed::check(4,765,477,328173);
    mixed::check(5,678,408,247203);
    mixed::check(6,599,347,184462);
    mixed::check(7,528,294,136722);
    mixed::check(8,465,249,101130);
    local::check(3,{0,1,6,16,32});
    local::check(4,{0,1,12,106,686,2976,8608,15552,39520,91904,184832,242432,152576});
}
