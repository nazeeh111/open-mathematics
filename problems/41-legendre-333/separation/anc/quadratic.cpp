// Independent centered enumeration over inert primes. Keep translations
// in the data. Only the positive multiset is reduced by dilation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using LL=long long;
using Set=array<unsigned char,5>;
struct Pair { int a,b; };
int residue(int a,int p){return (a%p+p)%p;}
static const int orbitPower[18]={1,10,26,2,20,15,4,3,30,8,6,23,16,12,9,32,24,18};
template<int p> struct Quadratic {
    int d=0;
    Pair powers[37];
    bool square[p]{};
    Pair mul(Pair u,Pair v)const{
        return {residue(u.a*v.a+d*u.b*v.b,p),residue(u.a*v.b+u.b*v.a,p)};
    }
    void init(){
        for(int i=0;i<p;i++)square[(i*i)%p]=true;
        for(d=2;square[d];d++){}
        assert(d<12);
        static_assert((p+1)%37==0);
        Pair v{1,0};
        for(int a=1;a<p&&!v.b;a++)if(square[residue(1+d*a*a,p)]){
            int b=1;
            while(b<p&&residue(b*b-1-d*a*a,p))b++;
            if(b==p)continue;
            v={1,0};
            for(int h=0;h<(p+1)/37;h++)v=mul(v,{b,a});
        }
        powers[0]={1,0};
        for(int i=1;i<37;i++)powers[i]=mul(powers[i-1],v);
        assert(v.b!=0&&mul(powers[36],v).a==1&&mul(powers[36],v).b==0);
    }
    int length(Pair x)const{return residue(x.a*x.a-d*x.b*x.b,p);}
    bool real(Pair x)const{return square[residue(334-x.a*x.a+2*d*x.b*x.b,p)];}
    bool circle(Pair x,Pair R)const{
        auto y=Pair{R.a-x.a,R.b-x.b};
        return (length(y)+length(x))%p==334%p;
    }
    // Subtract two circle equations. A singular coefficient matrix can
    // be handled by checking just one linear equation and the circles.
    bool through(Pair x,Pair y,Pair z)const{
        int e=length(x),f=length(y)-e,g=length(z)-e;
        int v=residue(y.a-x.a,p),t=residue(z.a-x.a,p);
        int w=residue(d*(x.b-y.b),p),s=residue(d*(x.b-z.b),p);
        int det=residue(v*s-t*w,p);
        int a=residue(f*s-g*w,p),b=residue(v*g-t*f,p);
        if(det){
            int i=residue(a-det*x.a,p),j=residue(b-det*x.b,p);
            return (length({i,j})-LL(334-e)*det*det)%p==0;
        }
        if(a||b)return false;
        if(!v&&!w){v=t;w=s;f=g;}
        if(!v&&!w)return true;
        int inv=1;while(inv<p&&residue(inv*(v?v:w),p)!=1)inv++;
        assert(inv<p);
        for(int i=0;i<p;i++){
            Pair r=v?Pair{residue((f-w*i)*inv,p),i}:Pair{i,residue(f*inv,p)};
            if(circle(x,r)&&circle(y,r)&&circle(z,r))return true;
        }
        return false;
    }
    Pair eval(const Set&a,int n,int i)const{
        int r=0,s=0;
        for(int j=0;j<n;j++){
            auto q=powers[(orbitPower[i]*a[j])%37];r+=q.a;s+=q.b;
        }
        return {r%p,s%p};
    }
    int check(const Set&a,int n,const Set&b,int m,int bit)const{
        for(int k=0;k<18&&bit;k+=3){
            Pair pnt[3];
            for(int i=0;i<3;i++){
                auto r=eval(a,n,k+i),s=eval(b,m,k+i);
                pnt[i]={r.a-s.a,r.b-s.b};
            }
            if((bit&1)&&(!real(pnt[0])||!real(pnt[1])||!real(pnt[2])))bit-=1;
            if((bit&2)&&!through(pnt[0],pnt[1],pnt[2]))bit-=2;
        }
        return bit;
    }
};
Quadratic<73> A;
Quadratic<443> B;
Quadratic<739> C;
using U=uint64_t;
U mark(const Set&s,int n){U v=0;for(int i=0;i<n;i++)v|=U(1)<<s[i];return v;}
struct Data{
    U mask;
    Set signs;
    uint8_t h[18][2];
};
struct Rep{
    Set least;
    int start,size;
};
struct Catalog{
    vector<Data> actual;
    vector<Rep> rep;
    int n;
    void scan(int i,Set x){
        if(i<n){
            for(int k=i?x[i-1]:0;k<37;k++){
                x[i]=k;scan(i+1,x);
            }
            return;
        }
        int first=int(actual.size());
        Set a[36];
        for(int j=1;j<=36;j++){
            Set y{};
            for(int k=0;k<n;k++)y[k]=(j*x[k])%37;
            sort(y.begin(),y.begin()+n);
            if(y<x)return;
            a[j-1]=y;
        }
        sort(a,a+36);
        int h=int(unique(a,a+36)-a);
        for(int k=0;k<h;k++){
            Data z{};z.signs=a[k];z.mask=mark(a[k],n);
            for(int i=0;i<18;i++){
                auto w=A.eval(a[k],n,i);
                z.h[i][0]=w.a;z.h[i][1]=w.b;
            }
            actual.push_back(z);
        }
        rep.push_back({x,first,h});
    }
    void generate(int m){
        n=m;
        scan(0,{});
        static int totals[]={1,37,703,9139,91390,749398};
        assert(int(actual.size())==totals[n]);
    }
};
int business(const Data&x,const Data&y){
    int b=3;
    for(int k=0;k<18&&b;k+=3){
        Pair g[3];
        for(int i=0;i<3;i++)g[i]={x.h[k+i][0]-y.h[k+i][0],x.h[k+i][1]-y.h[k+i][1]};
        if((b&1)&&(!A.real(g[0])||!A.real(g[1])||!A.real(g[2])))b-=1;
        if((b&2)&&!A.through(g[0],g[1],g[2]))b-=2;
    }
    return b;
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);
    A.init();B.init();C.init();
    assert(A.d<12&&B.d<12&&C.d<12);
    bool seen[37]{};
    for(int i=0;i<18;i++){
        int j=orbitPower[i];assert(!seen[j]&&10*j%37==orbitPower[(i/3)*3+(i+1)%3]);
        seen[j]=seen[37-j]=true;
    }
    int k=atoi(argv[1]),n=(k+1)/2,m=k/2,lo=atoi(argv[2]),hi=atoi(argv[3]);
    Catalog X,Y;X.generate(n);
    if(n>m)Y.generate(m);
    const auto& partners=n>m?Y.actual:X.actual;
    int size=int(X.rep.size());hi=min(hi,size);
    assert(0<=lo&&lo<hi);
    if(argc==5){
        printf("catalog %d %d %d %d %d\n",k,size,A.d,B.d,C.d);return 0;
    }
    LL raw=0,records=0;
    LL h[3][2]{};
    for(int i=lo;i<hi;i++){
        auto r=X.rep[i];
        const Data&x=X.actual[r.start];assert(x.signs==r.least);
        for(int j=(n>m?0:r.start);j<int(partners.size());j++){
            auto& y=partners[j];
            if(x.mask&y.mask)continue;
            int w=r.size*((n==m&&j>=r.start+r.size)?2:1);
            raw+=w;records++;
            int z=business(x,y);
            if(!z)continue;
            h[0][0]+=(z&1);h[0][1]+=(z>>1);
            z=B.check(x.signs,n,y.signs,m,z);
            h[1][0]+=(z&1);h[1][1]+=(z>>1);
            if(!z)continue;
            z=C.check(x.signs,n,y.signs,m,z);
            h[2][0]+=(z&1);h[2][1]+=(z>>1);
            for(int q=0;q<2;q++)if(z>>q&1){
                printf("left %d %d %d",k,2+q,w);
                for(int t=0;t<n;t++)printf(" %d",x.signs[t]);
                for(int t=0;t<m;t++)printf(" %d",y.signs[t]);
                printf("\n");
            }
        }
    }
    printf("checked %d %d %d %d %lld %lld",k,lo,hi,size,records,raw);
    for(auto& a:h)for(LL b:a)printf(" %lld",b);
    printf("\n");
}
