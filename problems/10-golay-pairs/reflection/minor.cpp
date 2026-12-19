// Enumerate candidates for the two palindromes by factoring in x=z+1/z.
// Invocation: minor m weight [last_s [first_s]], with odd m and weight 2,4,6.
// Bit j represents the coefficient of exponent j, including in printed masks.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <cstdlib>
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=bitset<384>;
struct P{
  U a=0,b=0,c=0;
  bool operator<(const P& y)const{return c!=y.c?c<y.c:b!=y.b?b<y.b:a<y.a;}
  P operator^(P v)const{return {a^v.a,b^v.b,c^v.c};}
  P operator<<(int k)const{
     assert(0<=k&&k<192);
     if(k>=128)return {0,0,a<<(k-128)};
     if(k>=64)return P{0,a,b}<<(k-64);
     if(!k)return *this;
     return {a<<k,b<<k|a>>(64-k),c<<k|b>>(64-k)};
  }
  int deg()const{
     if(c)return 191-__builtin_clzll(c);
     if(b)return 127-__builtin_clzll(b);
     return a?63-__builtin_clzll(a):-1;
  }
  bool operator[](int i)const{return ((i<64?a:i<128?b:c)>>(i%64))&1;}
};
P mon(int j){return P{1,0,0}<<j;}
P rem(P a,P b){
    int v=b.deg(),k;
    assert(v>=0);
    while((k=a.deg()-v)>=0)a=a^(b<<k);
    return a;
}
P quotient(P a,P b){
    int v=b.deg(),k;P q;
    assert(v>=0);
    while((k=a.deg()-v)>=0){a=a^(b<<k);q=q^mon(k);}
    assert(a.deg()==-1);
    return q;
}
P gcd2(P a,P b){
    while(b.deg()>=0){P r=rem(a,b);a=b;b=r;}
    return a;
}
P prod(P a,P b){
    if(b.deg()==0)return a;
    P p;int d=b.deg();
    assert(a.deg()+d<192);
    while(d>=0){p=p^(a<<d);b=b^mon(d);d=b.deg();}
    return p;
}
void factors(P f,map<P,int>& out,int k=1){
    int d=f.deg();
    if(d<1)return;
    if(d==1){out[f]+=k;return;}
    int a=0;while(!f[a])++a;
    if(a){
        out[mon(1)]+=a*k;
        factors(quotient(f,mon(a)),out,k);return;
    }
    if(!(0xAAAAAAAAAAAAAAAAULL&(f.a|f.b|f.c))){
         P g;for(int i=0;i<=d;i+=2)if(f[i])g=g^mon(i/2);
         factors(g,out,2*k);return;
    }
    // First nonconstant fixed point for the squaring map.
    P left[192]{},right[192]{},s=mon(0);
    for(int i=1;i<d;i++){
        s=rem(s<<2,f);
        P x=s^mon(i),y=mon(i);int j;
        while((j=x.deg())>=0&&left[j].deg()>=0){x=x^left[j];y=y^right[j];}
        if(j<0){
           P a=gcd2(f,y);assert(a.deg()>0&&a.deg()<d);
           factors(a,out,k);factors(quotient(f,a),out,k);
           return;
        }
        left[j]=x;right[j]=y;
    }
    // f is primary. Split repeated odd powers if needed.
    P der;for(int i=1;i<=d;i+=2)if(f[i])der=der^mon(i-1);
    P g=gcd2(f,der);
    if(g.deg()>0){factors(g,out,k);factors(quotient(f,g),out,k);}
    else out[f]+=k;
}
V basis[185], block[22][256];
void build(){
    for(int j=0;j<=168;j++)for(int b=1;b<256;b++)if(b>>(j%8)&1)block[j/8][b]^=basis[j]<<(168-j);
}
V expand(P p,int d){
    assert(d<=168&&d==p.deg());
    V r;
    U chunks[3]={p.a,p.b,p.c};
    for(int j=0;j<=d/8;j++)r^=block[j][255 & (chunks[j>>3]>>(8*(j&7)))];
    return r>>(168-d);
}
P compress(V v,int d){
    P p;assert(d<=168&&v[0]&&v[2*d]);
    for(int i=d;i>=0;i--)if(v[d+i]){p=p^mon(i);v^=basis[i]<<(d-i);}
    assert(v.none());return p;
}
V rev(const V& a,int l){V x;for(int i=0;i<=l;i++)x[l-i]=a[i];return x;}
V binom(int d){return V(1)^(V(1)<<d);}
V mul(const V& a,const V& b,int d){
    V x;for(int j=0;j<=d;j++)if(b[j])x^=a<<j;return x;
}
int N,m;
V J;
U all,nn,nF,nR,nU,nV,full,keep,largest;
string str(V a){
   string s;for(int j=0;j<=N;j++)s+=a[j]?'1':'0';return s;
}
struct Factor{P f;int e;int h=0;};
struct Trial{
 int s,t,L,w,E,F,deg,lo,hi;V W;
 vector<Factor> fac;
 P pow[384];
 bool obtain(const V& x,int r,V& v)const{
    V y=(x<<r)^J;v=y;
    for(int j=r;j<=N;j*=2)v^=v<<j;
    v&=J;
    return (v^(v<<r))==y;
 }
 void leaf(P a,P b)const{
   ++nn;
   int d=a.deg(),u=(N-t-2*d-E)/2,v=w-u;
   assert(u>=1&&v>=1);
   ++nF;
   V p=expand(a,d)<<u;if(E)p^=p<<1;
   V U,T;
   if(!obtain(p,t,U))return;
   ++nU;
   V q=expand(b,deg-d)<<v;if(F)q^=q<<1;
   if(!obtain(q,s,T))return;
   ++nV;
   if(!U[0]||!T[0]||!U[N-t]||!T[N-s])return;
   if((U^rev(U,N))!=J||(T^rev(T,N))!=J)return;
   V A=U&T,B=(U^A)>>s;
   if(!A[0]||!A[L]||!B[0]||!B[L]||(A>>(L+1)).any()||(B>>(L+1)).any())return;
   if((A^(B<<s))!=U||(A^(rev(B,L)<<t))!=T)return;
   ++full;
   if((A^B^rev(A^B,L))!=W)return;
   assert((mul(A,rev(A,L),L)^mul(B,rev(B,L),L))==(V(1)<<L));
   assert((mul(U,T,N)^mul(J,A,N))==(V(1)<<N));
   keep++;
   cout<<"hit "<<m<<" "<<s<<" "<<t<<" "<<L<<" "<<w<<" "<<W.count()<<" "<<str(U)<<" "<<str(T)<<endl;
 }
 void dfs(int i,P a,P b)const{
    if(a.deg()>hi||b.deg()>deg-lo)return;
    if(i==int(fac.size())){leaf(a,b);return;}
    const Factor& t=fac[i];
    int k=t.e;
    const P* z=pow+t.h;
    for(int j=0;j<=k;j++){
        if(a.deg()+z[j].deg()>hi||b.deg()+z[k-j].deg()>deg-lo)continue;
        dfs(i+1,j?prod(a,z[j]):a,j<k?prod(b,z[k-j]):b);
    }
 }
 void test(int val,const V& pat){
    w=val; W=pat;++all;
    int h=L-2*w;
    // Remove the low monomial and any obligatory factors (1+z).
    E=(N-t)%2;F=(N-s)%2;
    V target=mul(J,W>>w,h)^((binom(s)^(binom(s)<<t))<<(L-w));
    for(int j=0;j<E+F;j++){
       V z=target;for(int l=1;l<384;l*=2)z^=z<<l;
       assert(!z[383]);
       assert((z^(z<<1))==target);target=z;
    }
    deg=(N+h-E-F)/2;
    P p=compress(target,deg);
    map<P,int> counts;
    factors(p,counts);
    P chk=mon(0);fac.clear();U size=1;
    for(auto [f,k]:counts){
        fac.push_back({f,k});size*=k+1;
        for(int i=0;i<k;i++)chk=prod(chk,f);
    }
    assert((chk^p).deg()<0);
    sort(fac.begin(),fac.end(),[](Factor a,Factor b){return a.f.deg()>b.f.deg();});
    largest=max(largest,size);nR+=size;
    int at=0;
    for(auto& t:fac){
        assert(at+1+t.e<=384);
        t.h=at;pow[at++]=mon(0);
        for(int j=1;j<=t.e;j++){pow[at]=prod(pow[at-1],t.f);at++;}
    }
    lo=(N-t-E)/2+1-w;hi=(N-t-E)/2-1;
    dfs(0,mon(0),mon(0));
 }
 void go(int ss,int tt,int kind){
   s=ss;t=tt;L=N-s-t;
   for(int i=2;2*i<L;i++){
       V one=binom(L-2*i)<<i;
       if(kind==2)test(i,one);
       else for(int j=i+1;2*j<L;j++){
           V two=one^(binom(L-2*j)<<j);
           if(kind==4)test(i,two);
           else for(int k=j+1;2*k<L;k++)test(i,two^(binom(L-2*k)<<k));
       }
   }
 }
};
int main(int argc,char**argv){
 assert(argc>=3&&argc<=5);m=atoi(argv[1]);N=2*m-1;
 int wt=atoi(argv[2]);assert(wt==2||wt==4||wt==6);
 assert(m<=85&&m>=5&&m%2==1);
 J=(V(1)<<(N+1))^V(1);
 for(int l=1;l<384;l*=2)J^=J<<l;
 assert(J.count()==size_t(N+1));
 basis[0]=1;for(int i=1;i<=180;i++)basis[i]=basis[i-1]^(basis[i-1]<<2);
 build();int hi=argc>3?atoi(argv[3]):m,lo=argc>4?atoi(argv[4]):1;
 assert(1<=lo&&lo<=hi&&hi<=m);
 for(int s=lo;s<=hi;s++){
    for(int t=s+1;t<=m&&N-s-t>=(m-1)/2;t++)Trial().go(s,t,wt);
    if(s%2==1)cerr<<s<<" "<<all<<" "<<nR<<" "<<nF<<" "<<keep<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 cout<<"summary "<<all<<" polys "<<nR<<" maxdiv "<<largest<<" leaves "<<nn<<" act "<<nF<<" u "<<nU<<" v "<<nV<<" masks "<<full<<" keep "<<keep<<endl;
}
