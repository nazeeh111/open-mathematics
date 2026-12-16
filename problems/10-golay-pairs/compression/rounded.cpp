// Start with rounded boundaries, choose the even runs on the right,
// and test consistency of the *same* odd-cardinality partition under
// several projections. Resolve survivors with ordinary polynomial division.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {
using Word=std::uint64_t;
using Bits=__uint128_t;
constexpr int MAX=255;
int degree(Bits x){
    if(x>>64)return 127-__builtin_clzll(Word(x>>64));
    return x?63-__builtin_clzll(Word(x)):-1;
}
int order(Bits x){
    assert(x);
    return Word(x)?__builtin_ctzll(Word(x)):64+__builtin_ctzll(Word(x>>64));
}
Word rev(Word n){
#if defined(__clang__)
    return __builtin_bitreverse64(n);
#else
    Word z=0;for(int i=0;i<64;i++){z=z*2+(n&1);n>>=1;}return z;
#endif
}
Bits reflect(Bits a,int n){
    assert(1<=n&&n<=128);
    return ((Bits(rev(Word(a)))<<64)|rev(Word(a>>64)))>>(128-n);
}
bool necessary(Bits p){
    if(!p)return false;
    p>>=order(p);
    Bits a=reflect(p,degree(p)+1);
    while(a&&p){
        if(degree(a)<degree(p))std::swap(a,p);
        a^=p<<(degree(a)-degree(p));
    }
    return (a|p)==1;
}
// The recovered polynomial u is normalized by u(1)=0, i.e. the
// same choice of orientation in every projection. Both endpoint
// coefficients of p are assumed to survive the projection.
bool projected(Bits p,int l,Bits& u){
    if(!l){u=0;return true;}
    Bits a=reflect(p,l+1),b=p,v=0;
    u=1;
    int i=degree(a),j=l;
    while(i>0){
        if(i<j){std::swap(i,j);std::swap(a,b);std::swap(u,v);}
        a^=b<<(i-j);u^=v<<(i-j);
        i=degree(a);
    }
    if(i<0)return false;
    if((u>>l)&1)u^=p;
    for(int k=0;k<l;k++){
        u<<=1;
        if((u>>l)&1)u^=p;
    }
    if(__builtin_parityll(Word(u)^Word(u>>64)))u^=p;
    return true;
}
Word fold(Bits x,int start,int d){
    assert(d>0&&d<64);
    Word g=0,mask=(Word(1)<<d)-1;
    while(x){g^=Word(x)&mask;x>>=d;}
    int b=(start%d+d)%d;
    return ((g<<b)&mask)^(g>>(d-b));
}

struct Poly{
    Word a[8]{};
    bool bit(int i) const{return (a[i/64]>>(i%64))&1;}
    void flip(int i){a[i/64]^=Word(1)<<(i%64);}
    int deg() const{
        for(int j=7;j>=0;j--)if(a[j])return 64*j+63-__builtin_clzll(a[j]);
        return -1;
    }
    void add(const Poly& b,int shift){
        assert(shift>=0);
        int h=shift/64,k=shift%64;
        for(int i=7;i>=h;--i){
            a[i]^=b.a[i-h]<<k;
            if(k&&i>h)a[i]^=b.a[i-h-1]>>(64-k);
        }
    }
    void twice(){
        for(int i=7;i;i--)a[i]=(a[i]<<1)|(a[i-1]>>63);
        a[0]<<=1;
    }
};
bool ordinary(int m,const std::vector<int>& sites,Word choices,const std::vector<int>& tie){
    Poly s;
    for(int i:sites)s.flip(i);
    for(int j=0;j<int(tie.size());j++){
        int u=tie[j];
        s.flip((choices>>j)&1?u:2*m-1-u);
    }
    int lo=0,hi=s.deg();
    while(!s.bit(lo))lo++;
    int l=hi-lo;
    assert(l>0&&l<2*m);
    Poly a,b,p,u,v;
    for(int j=0;j<=l;j++)if(s.bit(lo+j)){a.flip(l-j);b.flip(j);}
    p=b;u.flip(0);
    int i=l,j=l;
    while(i>0){
        if(i<j){std::swap(a,b);std::swap(i,j);std::swap(u,v);}
        a.add(b,i-j);u.add(v,i-j);i=a.deg();
    }
    if(i<0)return false;
    if(u.bit(l))u.add(p,0);
    for(i=0;i<l;i++){
        u.twice();
        if(u.bit(l))u.add(p,0);
    }
    for(i=0;i<8;i++)if(u.a[i]&~p.a[i])return false;
    for(int d=1;d<=l;d++){
        int e=0;
        for(j=0;j+d<=l;j++)if(p.bit(j)&&p.bit(j+d)&&u.bit(j)==u.bit(j+d))e++;
        assert(!(e%2));
    }
    return true;
}

struct Line{int q,base,first,last;Bits fixed;};
struct Answer{int q,start;Bits u;};
struct Run{
    Word raw=0,vertical=0,passed=0,ok=0;
    int m;
    explicit Run(int length):m(length){}
    void slope(int d,int l){
        std::vector<int> sites,tie;
        // Loop over runs of the right half, whose internal boundaries
        // are nearest integers. At each tied boundary remove its site.
        int a=0;
        for(int j=1;a<m;j++){
            int p=j*d,xx=p/(2*l),rem=p%(2*l);
            int e=std::min(m,xx+(rem>l));
            while(a<e){
                sites.push_back(j%2?m+a:m-1-a);
                a++;
            }
            if(a<m&&rem==l){
                tie.push_back(j%2?m-1-a:m+a);
                a++;
            }
        }
        int h=int(tie.size());
        assert(h>=1&&2*h<64&&sites.size()+h==size_t(m));
        Word last=(Word(1)<<h)-1;
        raw+=last;
        int r=d/2;
        int j0=l%2?r:0;
        auto col=[&](int s){
            int z=((2*(s-m)+1)*l%(2*d)+2*d)%(2*d);
            assert(0<z&&z<d);
            return z/2;
        };
        if(r<128){
            Bits z=Bits(h%2)<<j0;
            for(int s:sites)z^=Bits(1)<<col(s);
            if(!necessary(z))return;
        }
        vertical+=last;
        // This coordinate is an integer linear combination of the
        // physical index and the column (up to a fixed offset and scale).
        // The tied sites all lie on column j0.
        std::vector<Line> lines;
        if(h>=5){
            int t=-r;
            while((t*l-1)%d)t++;
            int anchor=m+(d-1)/2-h*d;
            for(int q:{-3,3,-8,8,-12,12,-1,1,-5,5}){
                auto coord=[&](int s){
                    int j=col(s)-j0;
                    assert((s-anchor-j*t)%d==0);
                    return (s-anchor-j*t)/d+q*j;
                };
                int first=10000,high=-10000;
                for(int s:sites){first=std::min(first,coord(s));high=std::max(high,coord(s));}
                int base=std::min(first,0);
                if(std::max(2*h-1,high)-base>=128)continue;
                Bits b=0;
                for(int s:sites)b^=Bits(1)<<(coord(s)-base);
                lines.push_back({q,base,first,high,b});
            }
        }
        // Gray order on the actual tie choices. Initially every tie
        // rounds upward. Each move transfers just one site to its mirror.
        Word D=l%2?last<<h:last;
        for(int j=0;j<h;j++)assert(tie[j]==m+((d-1)/2+j*d)*(l%2?-1:1)-(l%2));
        for(Word i=1;i<=last;i++){
            int j=__builtin_ctzll(i);
            D^=(Word(1)<<(h+j))|(Word(1)<<(h-1-j));
            Answer results[10];
            int n=0;
            bool feasible=true;
            for(const Line& line:lines){
                int f=std::min(line.first,__builtin_ctzll(D));
                int e=std::max(line.last,63-__builtin_clzll(D));
                Bits p=(line.fixed^(Bits(D)<<(-line.base)))>>(f-line.base);
                // If either endpoint cancels in the projected support
                // we do not use the degree bound for this direction.
                if(!(p&1)||degree(p)!=e-f)continue;
                Bits u;
                if(!projected(p,e-f,u)){feasible=false;break;}
                for(int k=0;k<n;k++){
                    int v=std::abs(line.q-results[k].q);
                    if(fold(u,f,v)!=fold(results[k].u,results[k].start,v)){
                        feasible=false;break;
                    }
                }
                if(!feasible)break;
                results[n++]={line.q,f,u};
            }
            if(!feasible)continue;
            passed++;
            Word choice=i^(i>>1);
            if(ordinary(m,sites,choice,tie)){
                ok++;
                std::cout<<"hit "<<m<<" "<<d<<" "<<l<<" "<<choice<<std::endl;
            }
        }
    }
};
}
int main(int argc,char**argv){
    assert(argc>=3);
    bool sweep=std::stoi(argv[1]);
    for(int i=2;i<argc;i++){
        int m=std::stoi(argv[i]);
        assert(m>=5&&m<=MAX&&m%2==1&&(sweep||m<=47));
        Run run(m);
        for(int r=1;r<m;r++){
            int d=2*r+1;
            if(sweep&&(r<4||d==2*m-1||m%d==0))continue;
            for(int l=1;l<=r;l++){
                if(sweep&&l==1)continue;
                if(std::gcd(d,l)!=1||(r==m-1&&l==r))continue;
                run.slope(d,l);
            }
        }
        std::cout<<"slopes "<<m<<" "<<sweep<<" "<<run.raw<<" "<<run.vertical
                 <<" "<<run.passed<<" "<<run.ok<<std::endl;
    }
    return 0;
}
