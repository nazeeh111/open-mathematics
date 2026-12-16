// First arbitrary-span enumeration by forced classes of distances.
// Compile with -DUNALIGNED to discard equal supports up to reversal.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
#include <stdexcept>

namespace tcp {
using N = int64_t;
using Z = __int128_t;
using U = uint32_t;
using Orbit = __uint128_t;
using Count = uint64_t;
constexpr int MAX=17;
using Ray = std::array<N,MAX>;
using Cone = std::vector<Ray>;
constexpr N limit=1000000000000LL;
int W;
Count prefixes[MAX+1]{}, full[MAX+1]{}, nodes[MAX+1]{}, reduced[MAX+1]{}, sub[MAX+1]{};
Count maxr=0,mx=0;
struct Point {int r, side;};
struct Edge {int i,j; bool inner;};
struct Shape {
    int used=4,last=0;
    int layer[MAX]{};
    Point p[MAX]={{0,0},{0,1},{0,2},{0,3}};
    std::vector<Edge> edges;
    inline N value(const Edge& e,const Ray& x) const {
        N s=x[p[e.i].r], t=x[p[e.j].r];
        return e.inner ? 2*x[last]-std::abs(s-t) : s+t;
    }
    bool canonical(int ptn) const {
        for(int g=1;g<8;g++) {
            for(int j=1;j<=last+1;j++){
                int a=j==last+1?ptn:layer[j],b=0;
                for(int t=0;t<4;t++)if(a>>t&1)
                    b|=1<<(t^((g>>(t/2))&1)^((g&4)?2:0));
                if(b<a)return false;
                if(b>a)break;
            }
        }
        return true;
    }
    void add(int s) {
        if(used>=W)throw std::logic_error("too many sites");
        for(int i=0;i<used;i++)if(p[i].side==(s^1))edges.push_back({i,used,false});
        p[used++]={last,s};
    }
    Shape next(int pattern,bool done) const {
        Shape a=*this;
        ++a.last;a.layer[a.last]=pattern;
        for(int s=0;s<4;s++)if(pattern>>s&1)a.add(s);
        if(done){
            if(a.used!=W)throw std::logic_error("wrong site count");
            for(int i=0;i<W;i++)for(int j=i+1;j<W;j++)
                if(a.p[i].side==a.p[j].side)a.edges.push_back({i,j,true});
        }
        return a;
    }
};

Cone extend(const Cone& c,int r){
    Cone d=c;
    for(Ray& v:d)v[r]=v[r-1];
    d.push_back({});d.back()[r]=1;
    return d;
}
U active(const Ray& x,int last){
    U a=0;
    for(int i=1;i<=last;++i)if(x[i]>x[i-1])a|=U(1)<<i;
    return a;
}
struct Group {
    int edge;
    U mask;
    bool early;
    std::vector<U> terms;
};
using Record=std::pair<std::vector<N>,std::vector<N>>;
std::set<Record> survivors;
struct System {
    const Shape& a;
    const Cone& c;
    bool done;
    std::vector<Group> groups;
    std::vector<N> vals;
    int d;

    System(const Shape& aa,const Cone& cc,bool f) : a(aa),c(cc),done(f),d((int)c.size()) {
        vals.resize(d*a.edges.size());
        for(int k=0;k<(int)a.edges.size();k++){
            Edge e=a.edges[k];bool early=true;
            for(int j=0;j<d;j++) {
                N t=a.value(e,c[j]);
                vals[d*k+j]=t;
                if(t>c[j][a.last])early=false;
            }
            int l=0;
            for(;l<(int)groups.size();l++) {
                int p=groups[l].edge;
                if(std::equal(vals.data()+d*k,vals.data()+d*(k+1),vals.data()+d*p))break;
            }
            if(l==(int)groups.size())groups.push_back({k,0,(done||early),{}});
            U ebit=(U(1)<<e.i)|(U(1)<<e.j);
            groups[l].mask^=ebit;
            groups[l].terms.push_back(ebit);
        }
        if(groups.size()>127)throw std::logic_error("support guard");
    }
    N diff(int j,int k,int i) const {
        return vals[d*groups[j].edge+i]-vals[d*groups[k].edge+i];
    }
    bool meet(int j,int k) const {
        bool pos=false,neg=false;
        for(int i=0;i<d;i++) {
            N m=diff(j,k,i);
            if(m>0)pos=true;
            if(m<0)neg=true;
        }
        return pos&&neg;
    }
    Cone intersect(int j,int k) const {
        Cone q;
        for(int i=0;i<d;i++) {
            N a1=diff(j,k,i);
            if(a1==0)q.push_back(c[i]);
            if(a1<=0)continue;
            for(int h=0;h<d;h++) {
                N b1=-diff(j,k,h);
                if(b1<=0)continue;
                Ray v{};Z gcd=0;
                Z tmp[MAX]{};
                for(int t=1;t<=a.last;t++){
                    tmp[t]=Z(b1)*c[i][t]+Z(a1)*c[h][t];
                    Z b=tmp[t];
                    while(b){Z r=gcd%b;gcd=b;b=r;}
                }
                if(!gcd || tmp[a.last]/gcd>limit)throw std::overflow_error("ray");
                for(int t=1;t<=a.last;t++)v[t]=N(tmp[t]/gcd);
                mx=std::max(mx,Count(v[a.last]));
                if(std::find(q.begin(),q.end(),v)==q.end())q.push_back(v);
            }
        }
        if(q.empty())throw std::logic_error("empty slice");
        if(q.size()<3)return q;
        Cone out;
        for(int i=0;i<(int)q.size();i++){
            U u=active(q[i],a.last);
            bool redundant=false;
            for(int h=0;h<(int)q.size();h++){
                U t=active(q[h],a.last);
                if((t&u)==t && t!=u){redundant=true;break;}
            }
            if(!redundant)out.push_back(q[i]);
        }
        return out;
    }

    // Find a violated product of sign equations.
    Orbit sign(U* piv) const {
        Orbit tag[MAX]{};
        for(int j=0;j<(int)groups.size();j++)if(groups[j].early){
            auto& g=groups[j];
            U r=(g.mask<<1)|U((g.terms.size()/2)&1u);
            Orbit t=Orbit(1)<<j;
            while(r>1){
                int i=30-__builtin_clz(r);
                if(!piv[i]){piv[i]=r;tag[i]=t;break;}
                r^=piv[i];t^=tag[i];
            }
            if(r==1)return t;
        }
        return 0;
    }
    // Test all signs modulo independently negating the rows.
    bool exact(U* piv) const {
        U free=((U(1)<<W)-1)&~U(5);  // P_0 and Q_0 fixed
        for(int i=0;i<W;++i)if(piv[i])free &= ~(U(1)<<i);
        U u=free;
        while(true){
            U z=u;
            for(int i=0;i<W;i++)if(piv[i]){
                U val=__builtin_parity(piv[i]&(1|(z<<1)));
                z|=val<<i;
            }
            bool ok=true;
            for(auto& g:groups)if(g.early) {
                int t=0;
                for(U edge:g.terms)t+=1-2*__builtin_parity(z&edge);
                if(t){ok=false;break;}
            }
            if(ok)return true;
            if(!u)break;
            u=(u-1)&free;
        }
        return false;
    }
};
void dfs(const Shape&, const Cone&, bool);
void root(const Shape& a,const Cone& c){
    int left=W-a.used;
    ++prefixes[a.used];
    if(left<=2){
        for(int k:{0,1,4,5})if(__builtin_popcount(U(k))==left){
            auto r=a.next(k,true);
#ifdef UNALIGNED
            // Endpoints coincide. Compare the occupied arms at each
            // radius and the centre separately, in both orientations.
            unsigned x=0,y=0;
            for(int i=0;i<r.used;i++){
                Point pt=r.p[i];
                int bitpos=2*pt.r+(pt.side&1);
                (pt.side<2?x:y)|=1u<<bitpos;
            }
            unsigned mid=1u<<(2*r.last);
            unsigned revy=(y&mid)|((y&~mid&0x55555555u)<<1)|((y&0xaaaaaaaau)>>1);
            if(x==y||x==revy)continue;
#endif
            ++full[a.used];
            dfs(r,extend(c,r.last),true);
        }
    }
    for(int m=1;m<16;m++){
        if(__builtin_popcount(U(m))>left || !a.canonical(m))continue;
        auto r=a.next(m,false);
        dfs(r,extend(c,r.last),false);
    }
}
Record normalize(const Shape& a,const Cone& c){
    if(c.size()!=1)throw std::runtime_error("continuous family found");
    auto& v=c.front();
    Record r;
    N d=2*v[a.last],g=d;
    for(int j=0;j<W;j++){
        auto p=a.p[j];
        N t=p.side%2?d-v[p.r]:v[p.r];
        g=std::gcd(g,t);
        (p.side<2?r.first:r.second).push_back(t);
    }
    for(auto p:{&r.first,&r.second}){
        for(N& t:*p)t/=g;
        std::sort(p->begin(),p->end());
        if(std::adjacent_find(p->begin(),p->end())!=p->end())throw std::runtime_error("overlap");
        auto t=*p;for(N& x:t)x=d/g-x;
        std::reverse(t.begin(),t.end());
        if(t<*p)*p=t;
    }
    if(r.first>r.second)std::swap(r.first,r.second);
    return r;
}
void dfs(const Shape& a,const Cone& c,bool done){
    ++nodes[a.used];maxr=std::max(maxr,Count(c.size()));
    System s(a,c,done);
    int G=int(s.groups.size());
    auto odd=[&](int j){return bool(s.groups[j].terms.size()&1);};
    std::vector<std::pair<int,int>> need;
    bool active=false;
    for(int j=0;j<G;j++)if(s.groups[j].early && odd(j)){
        std::vector<std::pair<int,int>> t;
        for(int k=0;k<G;k++)if(k!=j && odd(k) && s.meet(j,k))t.emplace_back(j,k);
        if(t.empty())return;
        if(!active||t.size()<need.size())need.swap(t);
        active=true;
    }
    if(!active){
        U piv[MAX]{};
        Orbit cut=s.sign(piv);
        if(!cut&&!done){root(a,c);return;}
        if(!cut&&done){
            ++reduced[a.used];
            if(s.exact(piv)){
                ++sub[a.used];
                Record t=normalize(a,c);
                if(survivors.insert(t).second){
                    std::cout<<"hit";
                    for(N x:t.first)std::cout<<' '<<x;
                    std::cout<<" /";
                    for(N x:t.second)std::cout<<' '<<x;
                    std::cout<<std::endl;
                }
                return;
            }
        }
        for(int j=0;j<G;j++)for(int k=j+1;k<G;k++)
            if((!cut||(((cut>>j)^(cut>>k))&1))&&s.meet(j,k))need.emplace_back(j,k);
    }
    for(auto [j,k]:need)dfs(a,s.intersect(j,k),done);
}
void run(){
    Shape a;
    a.edges.push_back({0,1,false});a.edges.push_back({2,3,false});
    root(a,{});
    std::cout<<"level sites prefixes centers nodes linear exact"<<std::endl;
    for(int i=4;i<=W;i++)
        std::cout<<"level "<<i<<' '<<prefixes[i]<<' '<<full[i]<<' '<<nodes[i]<<' '<<reduced[i]<<' '<<sub[i]<<'\n';
    std::cout<<"end "<<W<<" rays "<<maxr<<" bound "<<mx<<" records "<<survivors.size()<<std::endl;
}
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    tcp::W=atoi(argv[1]);
    if(tcp::W<4||tcp::W>tcp::MAX)return 1;
    tcp::run();
}
