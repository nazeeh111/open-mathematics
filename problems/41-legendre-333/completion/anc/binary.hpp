// Simultaneous positions of the exceptional signs in three margin pairs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <limits>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <numeric>
#include <tuple>
#include <cstring>
#include <ctime>
using namespace std;
using U=uint64_t;
using I=int64_t;
constexpr int n=37, m=2*n, sz=1<<18;
constexpr U all=(U(1)<<n)-1;
using Vec=array<int,m>;
using T=array<int,3>;
[[noreturn]] void fail(int l){cerr<<"failed at line "<<l<<endl; exit(2);}
#define need(x) ((x)?void():fail(__LINE__))
U bit(int i){return U(1)<<i;}
U R(U z,int k){return ((z<<k)&all)^(z>>(n-k));}
int wt(U z){return __builtin_popcountll(z);}
U rev(U x){
    U r=x&1;
    for(int j=1;j<n;j++)if(x&bit(j))r^=bit(n-j);
    return r;
}
struct Pair{
    U x=0,y=0;
    Pair operator^(Pair a)const{return {x^a.x,y^a.y};}
    int parity(Pair b)const{return __builtin_parityll((x&b.x)^(y&b.y));}
    int weight()const{return wt(x)+wt(y);}
    bool get(int j)const{return j<n ? x&bit(j) : y&bit(j-n);}
    void flip(int j){if(j<n)x^=bit(j);else y^=bit(j-n);}
};
namespace Field{
int lg[sz],ex[2*sz],inv[sz],sqr[sz],root[sz],linear[sz];
int mul(int a,int b){return a&&b?ex[lg[a]+lg[b]]:0;}
U expand(int a){
    U r=U(a)<<1;
    return r^rev(r);
}
int compress(U x){
    if(x&1)x^=all;
    need(rev(x)==x);
    return (x>>1)&(sz-1);
}
int trace(U x){return compress(x^rev(x));}
U times(U x,U y){
    U z=0;
    while(y){int k=__builtin_ctzll(y);z^=R(x,k);y&=y-1;}
    return z;
}
int norm(U x){return compress(times(x,rev(x)));}
int one=sz-1;
void setup(){
    // Select generator 26 in the symmetric basis. Check its order before use.
    {
        constexpr int a=26;
        U g=expand(a);
        int u=one,ord=0;
        do {
            lg[u]=ord;ex[ord]=u;ex[ord+sz-1]=u;ord++;
            U v=U(u)<<1,r=v;
            // If v has no constant term add its negative powers.
            for(int j=1;j<=18;j++)if(v&bit(j))r^=bit(37-j);
            U w=times(r,g);need(!(w&1));
            u=(w>>1)&one;
        }while(u!=one&&ord<sz);
        need(ord==sz-1);
        cerr<<"generator "<<a<<" period "<<ord<<endl;
    }
    fill(linear,linear+sz,-1);
    for(int i=0;i<sz;i++){
        if(i)inv[i]=ex[sz-1-lg[i]];
        int j=mul(i,i);sqr[i]=j;root[j]=i;
        if(linear[i^j]<0)linear[i^j]=i;
    }
    for(int a=0;a<sz;a++)need(sqr[root[a]]==a&&(!a||mul(a,inv[a])==one));
}
struct Table{
    array<array<Pair,512>,4> lut;
    int a,b,c,d,e;
    Pair expand_at(int p,int q)const{
        return lut[0][p&511]^lut[1][p>>9]^lut[2][q&511]^lut[3][q>>9];
    }
    // v = p+zq, u obtained from two trace equations.
    Table(T x,T y){
        int A[2][4];
        for(int i=1;i<=2;i++)for(int j=0;j<4;j++){
            T v=j>=2?y:x;
            A[i-1][j]=trace(R(bit(j%2),n-v[0]) ^ R(bit(j%2),n-v[i]));
        }
        int det=mul(A[0][0],A[1][1])^mul(A[1][0],A[0][1]);
        need(det);
        auto solve=[&](U v,int j){
            int r=mul(inv[det],mul(A[0][j],A[1][1])^mul(A[1][j],A[0][1]));
            int s=mul(inv[det],mul(A[0][0],A[1][j])^mul(A[1][0],A[0][j]));
            U u=expand(r)^R(expand(s),1);
            v^=all;
            need(!(wt(u)%2)&&!(wt(v)%2));
            for(int k=1;k<=2;k++)need(trace(R(u,n-x[0])^R(u,n-x[k])^R(v,n-y[0])^R(v,n-y[k]))==0);
            return Pair{u,v};
        };
        Pair P=solve(1,2),Q=solve(2,3);
        for(int i=0;i<4;i++){
            Pair p=(i<2?P:Q);
            for(int j=0;j<512;j++){
                U z=expand(j<<(9*(i%2)));
                lut[i][j]={times(p.x,z),times(p.y,z)};
            }
        }
        auto M=[](Pair p){return norm(p.x)^norm(p.y);};
        auto L=[&](Pair p){return trace(R(p.x,n-x[0])^R(p.y,n-y[0]));};
        a=M(P);c=M(Q);b=M(P^Q)^a^c;
        d=L(P);e=L(Q);

    }
    template<class F> void each(F accept)const{
        for(int p=0;p<sz;p++){
            int l=mul(b,p)^e,k=mul(a,sqr[p])^mul(d,p)^one;
            auto emit=[&](int q){accept(expand_at(p,q));};
            if(!c){
                if(l)emit(mul(k,inv[l]));
                else if(!k)for(int j=0;j<sz;j++)emit(j);
            }else if(!l)emit(root[mul(k,inv[c])]);
            else {
                int h=linear[mul(mul(c,k),sqr[inv[l]])];
                if(h!=-1){
                    int r=mul(l,inv[c]),q=mul(h,r);
                    emit(q);emit(q^r);
                }
            }
        }
    }
};
}
struct Order{
    T a,b;
    int e,h;
    Pair fixed;
    int extras;
    void set(int i,int j,int k,int l,int r){
        e=i;h=j;a={0,1,k};b={0,l,r};
        for(int v:a)fixed.x|=bit(v);
        for(int v:b)fixed.y|=bit(v);
        need(l!=0);
        extras=(650-74-80*fixed.weight())/8;
        need(extras==12);
    }
    Pair adjust()const{return {((315+e)/2)%2?all:0,((315+h)/2)%2?all:0};}
    bool allowed(Pair w)const{return !(w.x&fixed.x)&&!(w.y&fixed.y);}
    bool binary(Pair w){
        for(int i=0;i<3;i++){
            U x=w.x^bit(a[i]),y=w.y^bit(b[i]);
            if((Field::norm(x)^Field::norm(y))!=Field::one)return false;
        }
        return true;
    }
};
constexpr int D=2048;
struct Projection{
    using V=array<int,m+1>;
    vector<V> eqs;
    vector<int> dual;
    array<array<I,4>,m> pen;
    array<array<I,512>,10> cost;
    I bound=650*D;
    int base;
    void init(const Order& o){
        for(int i=0;i<m;i++)if(o.fixed.get(i)){
            V w={};w[i]=1;w[m]=-9;eqs.push_back(w);
        }
        for(int k=0;k<2;k++){
            V w={};
            for(int j=0;j<n;j++)w[k*n+j]=1;
            w[m]=(k?o.h:o.e)-18;eqs.push_back(w);
        }
        for(int i=1;i<3;i++)for(int s=1;s<=18;s++){
            V w={};
            for(int k=0;k<2;k++){
                auto a=k?o.b:o.a;
                for(int d:{s,n-s}){
                    w[k*n+d]++;
                    w[k*n+(a[i]+d)%n]--;
                }
            }
            eqs.push_back(w);
        }
        // Approximate multipliers are only suggestions. All bounds below are exact.
        using Y=array<double,135>;
        vector<Y> basis;
        for(int j=0;j<int(eqs.size());j++){
            Y z={};copy(eqs[j].begin(),eqs[j].end(),z.begin());
            z[m+1+j]=1;
            for(const auto& t:basis){
                double h=inner_product(t.begin(),t.begin()+m,z.begin(),0.);
                for(int i=0;i<135;i++)z[i]-=h*t[i];
            }
            double v=sqrt(inner_product(z.begin(),z.begin()+m,z.begin(),0.));
            if(v<1e-7)continue;
            for(auto& w:z)w/=v;
            basis.push_back(z);
        }
        array<I,m+1> col={};
        for(int j=0;j<int(eqs.size());j++){
            double y=0;for(const auto& w:basis)y+=w[m]*w[m+1+j];
            need(abs(y)<100000);
            int v=lround(D*y);
            dual.push_back(v);
            for(int i=0;i<=m;i++)col[i]+=I(v)*eqs[j][i];
        }
        bound-=2*col[m];
        I least=0;
        for(int i=0;i<m;i++){
            pen[i].fill(I(1)<<45);
            for(int u=-9;u<=9;u+=2){
                int j=((u+9)/2)%4;
                if(!o.fixed.get(i)||u==-9)pen[i][j]=min(pen[i][j],I(D*u*u)-2*u*col[i]);
            }
            least+=*min_element(pen[i].begin(),pen[i].end());
        }
        for(int k=0;k<10;k++)for(int r=0;r<512;r++){
            I w=0;
            for(int j=0;j<9&&k%5*9+j<37;j++){
                auto& p=pen[37*(k/5)+9*(k%5)+j];
                int b=(r>>j)&1;
                w+=min(p[b],p[2+b]);
            }
            cost[k][r]=w;
        }
        need(abs(least-bound)<(I(1)<<31));base=int(least-bound);
    }
    bool allowed(Pair w){
        I a=0;
        for(int j=0;j<5;j++){
            a+=cost[j][(w.x>>(9*j))&511]+cost[j+5][(w.y>>(9*j))&511];
        }
        return a<=bound;
    }
};
