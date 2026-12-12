// Exhaustive check of the two finite inequalities, with fixed chain order.
// Path-free census: root every simple cycle at its least label in the
// original and in each reversed graph. Small controls only, not the proof.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

namespace {
using Edge = std::pair<int,int>;
using Graph = std::array<int,16>;
using Int = std::int64_t;
int bit(int i) { return 1<<i; }
int pop(int s) { return __builtin_popcount(unsigned(s)); }
bool arc(const Graph& g,int i,int j) { return g[i]&bit(j); }
Int graphs=0,cuts=0,active=0,tested=0,tight=0,mixed=0;
Int orders=0,positions=0,good=0,goodWeighted=0,goodH=0;
struct Census {
    int total=0;
    int lost[16][16]{};
};
Census cycles(const Graph& g,int n) {
    Census r{};
    int word[16]{};
    auto walk=[&](auto&& self,int u,int free,int l)->void{
        word[l-1]=u;
        if(l>=3 && arc(g,u,word[0])) {
            ++r.total;
            for(int i=0;i<l;++i)++r.lost[word[i]][word[(i+1)%l]];
        }
        for(int s=g[u]&free;s;s&=s-1) {
            int v=__builtin_ctz(unsigned(s));
            self(self,v,free^bit(v),l+1);
        }
    };
    for(int i=0;i<n-2;++i)walk(walk,i,bit(n)-bit(i+1),1);
    return r;
}
struct Data {
    Census base;
    int gain[16][16]{};
    Data(const Graph& g,int n,int only=-1) : base(cycles(g,n)) {
        for(int u=0;u<n;++u)for(int v=0;v<n;++v)if(arc(g,u,v)&&(only&bit(u))&&(only&bit(v))) {
            auto h=g;
            h[u]^=bit(v);h[v]^=bit(u);
            auto now=cycles(h,n);
            gain[u][v]=now.lost[v][u];
            if(now.total-base.total!=gain[u][v]-base.lost[u][v])std::abort();
        }
    }
};
void rank_test(int n,int k) {
    int m=n-k;
    Graph base{};
    std::vector<Edge> change;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j) {
        if(j<m)base[i]|=bit(j);
        else change.emplace_back(i,j);
    }
    for(int code=0;code<bit(int(change.size()));++code) {
        ++graphs;
        auto g=base;
        for(int i=0;i<int(change.size());++i) {
            auto [u,v]=change[i];
            if(code&bit(i))std::swap(u,v);
            g[u]|=bit(v);
        }
        Data d(g,n);
        for(int j=0;j<=m;++j)for(int X=0;X<bit(k);++X) {
            int A=bit(j)-1+(X<<m);
            if(!A||A==bit(n)-1)continue;
            ++cuts;
            int f=0,rmin=n,before=0,after=0,lhs=0;
            bool xp=false,pp=false;
            for(int b=0;b<n;++b)if(!(A&bit(b)))for(int s=g[b]&A;s;s&=s-1) {
                int a=__builtin_ctz(unsigned(s)),r=0;
                for(int w=0;w<m;++w)r+=arc(g,a,w)&&arc(g,w,b);
                ++f;rmin=std::min(rmin,r);
                lhs+=(r-2*k+2)*(d.gain[b][a]+1);
                before+=d.base.lost[b][a];after+=d.gain[b][a];
                xp|=a<m||b<m;pp|=a>=m&&b>=m;
            }
            if(!f)continue;
            ++active;mixed+=xp&&pp;
            if(lhs>2*k*before)std::abort();
            tight+=lhs==2*k*before;
            if(rmin>=4*k-2) {
                ++tested;
                if(after>=before)std::abort();
            }
        }
    }
}
// Additional direct two-pivot tests at orders with a nonvacuous threshold.
// Filter by the chain returns before enumerating any cycles.
void larger_rank(int n) {
    int m=n-2,all=bit(n)-1;
    Int passed=0,both=0;
    for(int code=0;code<bit(2*m+1);++code) {
        Graph g{};
        int index=0;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j) {
            if(j>=m && (code&bit(index++)))g[j]|=bit(i);
            else g[i]|=bit(j);
        }
        int incoming[16]{};
        for(int b=0;b<n;++b)for(int s=g[b];s;s&=s-1)
            incoming[__builtin_ctz(unsigned(s))]|=bit(b);
        for(int j=0;j<=m;++j)for(int mask=0;mask<4;++mask) {
            int A=bit(j)-1+(mask<<m);
            if(!A||A==all)continue;
            bool xp=false,pp=false,ok=true;
            for(int b=0;b<n&&ok;++b)if(!(A&bit(b)))for(int s=g[b]&A;s;s&=s-1) {
                int a=__builtin_ctz(unsigned(s));
                if(pop(g[a]&incoming[b]&(bit(m)-1))<6){ok=false;break;}
                xp|=a<m||b<m;pp|=a>=m&&b>=m;
            }
            if(!ok||(!pp&&!xp))continue;
            ++passed;both+=xp&&pp;
            auto old=cycles(g,n);
            Int gain=0,loss=0,lhs=0;
            for(int b=0;b<n;++b)if(!(A&bit(b)))for(int s=g[b]&A;s;s&=s-1) {
                int a=__builtin_ctz(unsigned(s));
                auto h=g;
                h[b]^=bit(a);h[a]^=bit(b);
                auto cur=cycles(h,n);
                if(cur.total-old.total!=cur.lost[a][b]-old.lost[b][a])std::abort();
                int r=pop(g[a]&incoming[b]&(bit(m)-1));
                gain+=cur.lost[a][b]+1;loss+=old.lost[b][a];
                lhs+=Int(r-2)*(cur.lost[a][b]+1);
            }
            if(gain>loss||lhs>4*loss)std::abort();
        }
    }
    std::cout<<"two pivots n "<<n<<" meeting threshold "<<passed<<" mixed "<<both<<std::endl;
}
void gap_test(int n,int k) {
    const int m=n-k;
    Int unit=1;
    for(int i=2;i<=n;++i)unit=std::lcm(unit,Int(i));
    for(int x=1;x<bit(n);++x)if(pop(x)==k && (n<=8 || x==(1|bit(n-1)))) {
        int piv[16]{},ordinary[16]{};
        int ix=0,ic=0;
        for(int i=0;i<n;++i) {
            if(x&bit(i))piv[ix++]=i;
            else ordinary[ic++]=i;
        }
        for(int code=0;code<bit(k*(k-1)/2);++code) {
            Graph g{};int p=0;
            for(int i=0;i<n;++i)for(int j=i+1;j<n;++j) {
                if((x&bit(i))&&(x&bit(j))&&(code&bit(p++)))g[j]|=bit(i);
                else g[i]|=bit(j);
            }
            ++orders;
            Data d(g,n,x);
            for(int t=0;t<m;++t) {
                Int D=0,H=0;
                for(int i=0;i<=t;++i)for(int j=t;j<m;++j) {
                    int slots=j-i+1;
                    D=std::max(D,(ordinary[j]-ordinary[i]+1-slots)*(unit/slots));
                }
                for(int i=0;i<k;++i) {
                    int a=std::min(ordinary[t],piv[i]),b=std::max(ordinary[t],piv[i]);
                    H+=unit/pop((bit(b+1)-bit(a))&~x);
                }
                int losses=0,gains=0;
                std::vector<Edge> endpoints;
                std::vector<Int> weights;
                for(int a=0;a<ordinary[t];++a)for(int b=ordinary[t]+1;b<n;++b)if(arc(g,b,a)) {
                    endpoints.emplace_back(a,b);
                    weights.push_back(unit/pop((bit(b)-bit(a+1))&~x));
                    losses+=d.base.lost[b][a];gains+=1+d.gain[b][a];
                }
                if(weights.empty())continue;
                ++positions;
                Int S=0,M=0;
                for(auto w:weights)S+=w;
                for(int subset=1;subset<bit(int(weights.size()));++subset) {
                    int used=0;Int score=0;
                    for(int i=0;i<int(weights.size());++i)if(subset&bit(i)) {
                        int need=bit(endpoints[i].first)|bit(endpoints[i].second);
                        if(used&need){score=-1;break;}
                        used|=need;score+=weights[i];
                    }
                    M=std::max(M,score);
                }
                if(2*M>H||D>H)std::abort();
                good+=2*(D+S)<=unit;goodWeighted+=2*(D+M)<=unit;goodH+=3*H<=unit;
                if((unit-D-M)*gains>(D+M)*losses)std::abort();
                if(2*(D+M)<=unit && gains>losses)std::abort();
            }
        }
    }
}
}
int main() {
    for(int n=3;n<=7;++n)for(int k=1;k<=3&&k<n;++k)rank_test(n,k);
    std::cout<<"rank graphs "<<graphs<<" cuts "<<cuts<<" nonempty "<<active
             <<" equality "<<tight<<" mixed "<<mixed<<" meeting threshold "<<tested<<std::endl;
    for(int n=8;n<=10;++n)larger_rank(n);
    for(int n=3;n<=8;++n)for(int k=2;k<=4&&k<n;++k)gap_test(n,k);
    gap_test(14,2); // the two extreme pivots supply a nonvacuous harmonic check
    if(!goodH)std::abort();
    std::cout<<"gap orders "<<orders<<" nonempty cuts "<<positions
             <<" sum passes "<<good<<" matching passes "<<goodWeighted
             <<" harmonic passes "<<goodH<<std::endl;
}
