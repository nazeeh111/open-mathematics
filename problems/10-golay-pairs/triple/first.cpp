// Weighted variant of ternary/first.cpp. Arguments: sites, twos, threes.
// Letters A through I denote the integers -4 through 4.
#ifdef NDEBUG
#error Enable assertions
#endif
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
int twos,threes;
using SWord=std::vector<N>;
using Signed=std::pair<SWord,SWord>;
std::set<Signed> all;
Count families=0;
Count prefixes[MAX+1]{}, full[MAX+1]{}, nodes[MAX+1]{}, reduced[MAX+1]{}, sub[MAX+1]{};
Count maxr=0,mx=0;
struct Point {int r, side;};
struct Edge {int i,j; bool inner;};
struct Shape {
    int used=4,last=0;
    int layer[MAX]{},val[MAX]{},nt=0,nh=0;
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
    int plain=0;
    U mask;
    bool early;
    std::vector<U> terms;
};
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
            if(l==(int)groups.size())groups.push_back({k,0,0,(done||early),{}});
            U ebit=(U(1)<<e.i)|(U(1)<<e.j);
            int w=a.val[e.i]*a.val[e.j];
            if(w%2)groups[l].mask^=ebit;
            groups[l].plain+=w;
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
            U r=(g.mask<<1)|U((g.plain/2)&1u);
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
        bool found=false; U u=free;
        while(true){
            U z=u;
            for(int i=0;i<W;i++)if(piv[i]){
                U val=__builtin_parity(piv[i]&(1|(z<<1)));
                z|=val<<i;
            }
            bool ok=true;
            for(auto& g:groups)if(g.early) {
                int t=0;
                for(U edge:g.terms)t+=(1-2*__builtin_parity(z&edge))*a.val[__builtin_ctz(edge)]*a.val[31-__builtin_clz(edge)];
                if(t){ok=false;break;}
            }
            if(ok){
                found=true;
                if(c.size()!=1){
                  ++families;
                  {
                    std::cout<<"family "<<W<<" "<<z;
                    for(int i=0;i<W;i++)std::cout<<" "<<a.p[i].side<<":"<<a.p[i].r<<":"<<a.val[i];
                    std::cout<<" rays";
                    for(auto v:c){std::cout<<" /";for(int i=1;i<=a.last;i++)std::cout<<" "<<v[i];}
                    std::cout<<std::endl;
                  }
                  if(!u)break;
                  u=(u-1)&free;
                  continue;
                }
                auto& v=c.front(); N span=2*v[a.last],gcd=span;
                for(int i=0;i<W;i++)gcd=std::gcd(gcd,v[a.p[i].r]);
                if(span/gcd>10000)throw std::runtime_error("length");
                Signed s;for(auto q:{&s.first,&s.second})q->resize(span/gcd+1);
                for(int i=0;i<W;i++){
                   Point p=a.p[i];int t=(p.side&1?span-v[p.r]:v[p.r])/gcd;
                   N& b=(p.side<2?s.first:s.second)[t];
                   if(b)throw std::runtime_error("site");
                   b=(1-2*int(z>>i&1))*a.val[i];
                }
                Signed best;
                for(int k=0;k<8;k++){
                   Signed r=s;
                   if(k&1)std::reverse(r.first.begin(),r.first.end());
                   if(k&2)std::reverse(r.second.begin(),r.second.end());
                   for(auto q:{&r.first,&r.second}){
                      int neg=q->at(0)<0?-1:1;
                      for(int i=0;i<(int)q->size();i++)q->at(i)*=neg*((i&1)&&(k&4)?-1:1);
                   }
                   if(r.second<r.first)r.first.swap(r.second);
                   if(!k||r<best)best=r;
                }
                if(all.insert(best).second){
                   std::cout<<"pair "<<W;
                   for(auto q:{&best.first,&best.second}){
                      std::cout<<" ";for(N x:*q)std::cout<<char('E'+x);
                   }
                   std::cout<<std::endl;
                }
            }
            if(!u)break;
            u=(u-1)&free;
        }
        return found;
    }
};
void dfs(const Shape&, const Cone&, bool);
void fill(Shape& s,const Cone& c,bool done,int i) {
    int remain=W-i;
    if(s.nt>twos||s.nh>threes||remain<twos+threes-s.nt-s.nh)return;
    if(i==s.used){
        if(s.val[0]*s.val[1]!=s.val[2]*s.val[3])return;
        dfs(s,c,done);
        return;
    }
    s.val[i]=1;fill(s,c,done,i+1);
    if(s.nt<twos){s.nt++;s.val[i]=2;fill(s,c,done,i+1);s.nt--;}
    if(s.nh<threes){s.nh++;s.val[i]=3;fill(s,c,done,i+1);s.nh--;}
}
void root(const Shape& a,const Cone& c){
    int left=W-a.used;
    ++prefixes[a.used];
    if(left<=2){
        for(int k:{0,1,4,5})if(__builtin_popcount(U(k))==left){
            auto r=a.next(k,true);

            ++full[a.used];
            fill(r,extend(c,r.last),true,a.used);
        }
    }
    for(int m=1;m<16;m++){
        if(__builtin_popcount(U(m))>left || !a.canonical(m))continue;
        auto r=a.next(m,false);
        fill(r,extend(c,r.last),false,a.used);
    }
}
void dfs(const Shape& a,const Cone& c,bool done){
    ++nodes[a.used];maxr=std::max(maxr,Count(c.size()));
    System s(a,c,done);
    int G=int(s.groups.size());
    auto odd=[&](int j){return bool(s.groups[j].plain&1);};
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
                if(c.size()==1)return;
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
    fill(a,{},false,0);
    std::cout<<"level sites prefixes centers nodes linear exact"<<std::endl;
    for(int i=4;i<=W;i++)
        std::cout<<"level "<<i<<' '<<prefixes[i]<<' '<<full[i]<<' '<<nodes[i]<<' '<<reduced[i]<<' '<<sub[i]<<'\n';
    std::cout<<"end "<<W<<" rays "<<maxr<<" bound "<<mx<<" records "<<all.size()<<" families "<<families<<std::endl;
}
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    tcp::twos=atoi(argv[2]);tcp::threes=atoi(argv[3]);
    tcp::W=atoi(argv[1]);
    int p=tcp::W+3*tcp::twos+8*tcp::threes;
    if(tcp::W<4||tcp::W>tcp::MAX||tcp::twos<0||tcp::threes<0)return 1;
    if(p!=5&&p!=13&&p!=17)return 1;
    tcp::run();
    return !std::cout.flush();
}
