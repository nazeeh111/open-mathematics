// Search for sign pairs with symmetric disagreement sets.
// The bit arithmetic for individual patterns is shared in substance with runmask.cpp.
// Arguments: group number and a half-open interval of masks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Poly=array<U,6>;
using Row=array<U,3>;
static constexpr int N=333,H=166;
static constexpr U top=(U(1)<<(N-320))-1;
static constexpr U half=(U(1)<<(H+1-128))-1;
static const Poly all={~U(0),~U(0),~U(0),~U(0),~U(0),top};
static inline int pop(U x){return __builtin_popcountll(x);}
static void need(bool b){if(!b){cerr<<"binary rank test failed\n";abort();}}
template<size_t n> static inline int get(const array<U,n>& x,int j){return (x[j>>6]>>(j&63))&1;}
template<size_t n> static inline void flip(array<U,n>& x,int j){x[j>>6]^=1ULL<<(j&63);}
template<size_t n> static inline int degree(const array<U,n>& x){
 for(int j=int(n)-1;j>=0;--j)if(x[j])return 64*j+63-__builtin_clzll(x[j]);
 return -1;
}
template<size_t n> static inline void add(array<U,n>& a,const array<U,n>& b){
 for(unsigned j=0;j<n;++j)a[j]^=b[j];
}
static inline int wt(const Poly& a){int k=0;for(U v:a)k+=pop(v);return k;}
static inline void left(Poly& a,const Poly& b,int d){
 int off=d>>6,r=d&63;
 for(int i=off;i<6;i++)a[i]^=b[i-off]<<r;
 if(r)for(int i=off+1;i<6;i++)a[i]^=b[i-off-1]>>(64-r);
}
static inline void rot(Poly& a,const Poly& b,int d){
 left(a,b,d);
 int off=(N-d)>>6,r=(N-d)&63;
 for(int i=off;i<6;i++)a[i-off]^=b[i]>>r;
 if(r)for(int i=off+1;i<6;i++)a[i-off-1]^=b[i]<<(64-r);
 a[5]&=top;
}
// Extended Euclidean algorithm on polynomials. For the Bezout
// coefficients work modulo X^333-1, a multiple of 1+...+X^332.
static bool invert(Poly x,Poly& out){
 Poly y=all,a{1},b{};
 for(;;){
    int i=degree(x),j=degree(y);
    if(!i||!j){
        out=!i?a:b;
        if(wt(out)%2)add(out,all);
        return true;
    }
    if(i<0||j<0)return false;
    if(i<j){swap(i,j);swap(x,y);swap(a,b);}
    left(x,y,i-j);
    rot(a,b,i-j);
 }
}
struct Linear {
    Row eq[167]{};
    int rhs[167]{};
    int rank=0;
    bool impose(Row v,int b){
       int k;
       while((k=degree(v))>=0){
           if(!get(eq[k],k)){
               eq[k]=v;rhs[k]=b;++rank;return true;
           }
           add(v,eq[k]);b^=rhs[k];
       }
       return !b;
    }
    Row solve(int value)const{
       Row x{};
       for(int i=0;i<=H;i++){
          if(!get(eq[i],i)){
             if(value&1)flip(x,i);
             value>>=1;
          }else{
             auto& v=eq[i];
             if((pop(x[0]&v[0])+pop(x[1]&v[1])+pop(x[2]&v[2])+rhs[i])&1)flip(x,i);
          }
       }
       need(value==0);return x;
    }
};
struct Summary {
 U patterns=0,gcd=0,counts=0,bad=0,linear=0,assignments=0,balanced=0,solutions=0;
 int free_max=0;
} ans;
static int color[N],theta[N],rep[N];
static int transforms;
static U omitted=0;
static int nbits,blocks[N],images[13][30];
static U permute(U u,int j){
    U z=0;
    while(u){
        int i=__builtin_ctzll(u);
        z|=1ULL<<images[j][i];u&=u-1;
    }
    return z;
}
static bool canon(U u,U v){
    for(int j=0;j<transforms;j++)if(permute(u,j)<v)return false;
    return true;
}
static U encode(const Poly& e){
    U m=0;
    for(int j=1;j<N;j++)if(get(e,j))m|=1ULL<<blocks[j];
    for(int j=1;j<N;j++)need(get(e,j)==int(m>>blocks[j]&1));
    return m;
}
static void exact(const Row& v){
    ++ans.assignments;
    int x[N],y[N],a=0,b=0;
    for(int i=0;i<N;i++){
        x[i]=theta[i]*(1-2*get(v,rep[i]));
        y[i]=x[i]*(1-2*(color[i]&1));
        a+=x[i];b+=y[i];
    }
    if(a!=1||b!=1)return;
    ++ans.balanced;
    for(int d=1;d<=H;d++){
        int z=0;
        for(int i=0;i<N;i++)z+=x[i]*x[(i+d)%N]+y[i]*y[(i+d)%N];
        need((z+2)%16==0);
        if(z!=-2)return;
    }
    ++ans.solutions;
    cout<<"solution\n";
    for(auto r:{x,y}){
       for(int i=0;i<N;i++)cout<<(r[i]<0?'-':'+');
       cout<<"\n";
    }
}
static void compare(int s,Row a,int b){
    int v=0;
    Row t{};
    for(int i=0;i<N;i++){
        int j=(i+s)%N;
        if(color[i]!=color[j])continue;
        v+=theta[i]*theta[j];
        if(i<(N-j)%N){
            flip(t,rep[i]);flip(t,rep[j]);
        }
    }
    need(t==a&&v==b);
}
static void one(U u){
    if(!canon(u,u))return;
    ++ans.patterns;
    Poly D{},E{},sign{};
    for(int j=1;j<N;j++)if(u>>blocks[j]&1)flip(D,j);
    if(!invert(D,E)){++ans.gcd;return;}
    need(!get(E,0)&&wt(E)%2==0);
    if(!canon(encode(E),u)){++omitted;return;}
    int n[4]{},first[4]{-1,-1,-1,-1};
    for(int i=0;i<N;i++){
        need(get(E,i)==get(E,(N-i)%N));
        int t=color[i]=get(D,i)+2*get(E,i);
        if(first[t]<0)first[t]=i;
        ++n[t];
        theta[i]=(i>H&&(t==1||t==2))?-1:1;
        if(theta[i]<0)flip(sign,i);
    }
    need(first[0]==0);
    if(n[3]%4){++ans.counts;return;}
    Linear r;
    int c=n[0]%4==3;
    for(int j=0;j<4;j++)if(n[j]){
        Row v{};flip(v,first[j]);need(r.impose(v,j?0:c));
    }
    // Exact sums on the two symmetric supports give two parity tests.
    for(int k:{0,3}){
        Row v{};
        for(int i=1;i<=H;i++)if(color[i]==k)flip(v,i);
        int goal=k==0?((n[0]-1)/2-c)/2:n[3]/4;
        if(!r.impose(v,goal&1)){++ans.counts;return;}
    }
    for(int s=1;s<=H;s++){
        Poly l{},q{},l2{},q2{},a{};
        rot(l,D,s);rot(q,E,s);rot(a,sign,s);
        rot(l2,D,N-s);rot(q2,E,N-s);
        int overlap=0,z=0;
        Row v{};
        for(int j=0;j<6;j++){
            U same=~((D[j]^l[j])|(E[j]^q[j]))&all[j];
            z+=pop(same)-2*pop(same&(sign[j]^a[j]));
            overlap+=pop(D[j]&q[j]);
            if(j<3){
                U other=~((D[j]^l2[j])|(E[j]^q2[j]));
                v[j]=same^other;
            }
        }
        need((overlap&1)&&((z+1)%4==0));
        v[2]&=half;
        // At the center there is only one incident pair of edges.
        if(!color[s])flip(v,0);
        // The edge crossing its own reflection has no sign variable.
        flip(v,(s%2)?(N-s)/2:s/2);
        if(ans.patterns%10007==0)compare(s,v,z);
        if(!r.impose(v,((z+1)/4)&1)){++ans.bad;return;}
    }
    ++ans.linear;
    int f=H+1-r.rank;
    ans.free_max=max(ans.free_max,f);if(f>=21){cerr<<"large "<<u<<" "<<f<<endl;exit(3);}
    for(int j=0;j<(1<<f);j++)exact(r.solve(j));
}


static int freebits;
static U forced;

static void init(int g){
    int roots[N],lookup[N];
    fill(lookup,lookup+N,-1);
    for(int i=0;i<N;i++)rep[i]=min(i,N-i);
    // Use the cyclic subgroup generated by t and the involution -1.
    // The final two groups use 112 as an extra generator.
    int m=(g<3?16:g<6?8:g==6?27:31);
    int a=(g<6?(g%3==0?1:g%3==1?4:7):1);
    int t=m;while(t%9!=a)t+=37;
    int size=(g<3?9:g<6?12:g==6?6:4);
    for(int j0=0;j0<=(g==7);j0++)for(int i=1;i<N;i++){
        if(g==7&&int(i%37==0)!=j0)continue;
        int l=i,b=rep[i];
        for(int j=0;j<size;j++){
            int f=l;
            for(int k=0;k<(g>=6?3:1);k++){
                b=min(b,rep[f]);f=f*112%N;
            }
            l=l*t%N;
        }
        need(l==i);
        if(lookup[b]<0){
            roots[nbits]=b;
            lookup[b]=nbits++;
        }
        blocks[i]=lookup[b];
    }
    const int dims[]={22,20,20,19,17,17,20,29};
    need(nbits==dims[g]);
    freebits=nbits;
    // At full H4 on j and all units on r, both bits at j=0 are forced.
    if(g==7){
        need(blocks[37]==27 && blocks[111]==28);
        forced=U(3)<<27;freebits=27;
    }
    for(int j=1;j<N;j++)if(gcd(N,j)==1&&roots[blocks[j]]==j){
        need(transforms<12);
        for(int i=0;i<nbits;i++)images[transforms][i]=blocks[j*roots[i]%N];
        ++transforms;
    }
    need(transforms==(g<3?12:g==6?6:9));
}
int main(int argc,char**argv){
    need(argc==4);
    int g=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    need(g>=0&&g<8);
    init(g);
    need(0<=lo&&lo<hi&&hi<=(1<<freebits));
    for(int j=lo;j<hi;j++)one(U(j)|forced);
    cout<<"task "<<g<<" "<<lo<<" "<<hi<<" "<<ans.patterns<<" "
        <<ans.gcd<<" "<<omitted<<" "<<ans.counts<<" "<<ans.bad<<" "<<ans.linear<<" "<<ans.free_max
        <<" "<<ans.assignments<<" "<<ans.balanced<<" "<<ans.solutions<<endl;
}
