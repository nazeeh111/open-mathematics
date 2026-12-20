// Sparse symmetric differences after a nonzero relative translation.
// Usage: offset m weight first_degree last_degree
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <string>
using namespace std;
using U=uint64_t;
using Z=bitset<320>;
int m,N,k;
Z J;
U polynomials=0,units=0,weights=0,aligned=0,valid=0;
Z reverseZ(Z q,int d){
    Z p;for(int i=0;i<=d;i++)p[d-i]=q[i];return p;
}
string printZ(const Z& p){
    string r;
    for(int i=0;i<=N;i++)r.push_back('0'+p[i]);
    return r;
}
// Fixed-size arithmetic for Euclidean division.
template<int n> struct F{
    U a[n]{};
    inline void toggle(int i){a[i/64]^=U(1)<<(i%64);}
    inline int deg()const{
        for(int j=n-1;j>=0;j--)if(a[j])return j*64+63-__builtin_clzll(a[j]);
        return -1;
    }
    inline int val()const{
        for(int j=0;j<n;j++)if(a[j])return j*64+__builtin_ctzll(a[j]);
        return -1;
    }
    inline int size()const{
        int x=0;for(int j=0;j<n;j++)x+=__builtin_popcountll(a[j]);return x;
    }
    inline void add(const F& b,int h){
        if(h<64){
            if(!h){for(int j=0;j<n;j++)a[j]^=b.a[j];}
            else{
                a[0]^=b.a[0]<<h;
                for(int j=1;j<n;j++)a[j]^=b.a[j]<<h|b.a[j-1]>>(64-h);
            }
        }else{
            int q=h/64,t=h%64;
            for(int j=q;j<n;j++)a[j]^=b.a[j-q]<<t;
            if(t)for(int j=q+1;j<n;j++)a[j]^=b.a[j-q-1]>>(64-t);
        }
    }
    Z bits()const{
        Z t;for(int j=n-1;j>=0;j--)t=(t<<64)^Z(a[j]);return t;
    }
};
// Find Q of degree below d with P# Q = z^d mod P.  An inverse of P#
// is maintained with coefficients of degree at most d.  A quotient
// shift h for the remainder never raises that bound.
template<int n> inline bool solve(const F<n>& p,F<n> r,int d,F<n>& q){
    F<n> b=p,x,y;x.a[0]=1;
    int i=d,j=d;
    for(;;){
        if(i==0)break;
        if(i<0)return false;
        if(j==0){x=y;break;}
        if(j<0)return false;
        if(i>=j){r.add(b,i-j);x.add(y,i-j);i=r.deg();}
        else{b.add(r,j-i);y.add(x,j-i);j=b.deg();}
    }
    // Reduce z^d x modulo p by a single high-to-low recurrence.
    assert(x.deg()<d);
    int w=d/64,h=d%64;
    U mask=U(1)<<h;
    for(int z=0;z<d;z++){
        for(int j=n-1;j>0;--j)x.a[j]=(x.a[j]<<1)|(x.a[j-1]>>63);
        x.a[0]<<=1;
        U c=U(0)-U((x.a[w]&mask)!=0);
        for(int j=0;j<n;j++)x.a[j]^=p.a[j]&c;
    }
    q=x;return true;
}
void check(const Z& a,const Z& b,int l,int offset,int d){
    Z owned=a|(reverseZ(a,l)<<(N-l));
    if(owned.count()!=2*a.count())return;
    int g=0;while(g<=N&&owned[g])++g;
    int f=N-l-g;
    if(g<=0||g>=f||f>m)return;
    for(int s:{g,f}){
        int t=N-l-s;
        Z u=a|(b<<s),v=a|(reverseZ(b,l)<<t);
        if((u|reverseZ(u,N))!=J)continue;
        assert(u.count()==size_t(m)&&v.count()==size_t(m));
        ++valid;
        cout<<"hit "<<m<<" "<<k<<" "<<s<<" "<<t<<" "<<l<<" "<<offset<<" "<<d<<" "<<printZ(u)<<" "<<printZ(v)<<endl;
    }
}
template<int n> void trial(int d,int i,int j,int l){
    // One of P and P# suffices. All four ordered and reflected
    // placements of the recovered rows are checked below.
    F<n> p,r,q;
    p.toggle(0);p.toggle(d);r=p;
    p.toggle(i);r.toggle(d-i);
    if(k==5){p.toggle(j);p.toggle(l);r.toggle(d-j);r.toggle(d-l);}
    ++polynomials;
    if(!solve(p,r,d,q))return;
    ++units;
    F<n> b=p;b.add(q,0);
    if(q.size()+b.size()!=m)return;
    ++weights;
    int L=q.deg(),h=b.val();
    assert(L+h==d&&h>0&&q.val()==0);
    if(L<(m-1)/2||L>N-2)return;
    ++aligned;
    Z a=q.bits(),c=b.bits()>>h;
    Z ar=reverseZ(a,L),cr=reverseZ(c,L);
    check(a,c,L,h,d);check(c,a,L,-h,d);
    check(ar,cr,L,-h,d);check(cr,ar,L,h,d);
}
template<int n> void degree(int d){
    if(k==3){for(int i=1;i<=d-i;i++)trial<n>(d,i,0,0);return;}
    for(int i=1;i+2<d;i++)for(int l=i+2;l<=d-i;l++)
        for(int j=i+1;j<l;j++)if(l<d-i||j<=d-j)trial<n>(d,i,j,l);
}
int main(int argc,char**argv){
    assert(argc==5);
    m=atoi(argv[1]);N=2*m-1;k=atoi(argv[2]);
    int lo=atoi(argv[3]),hi=atoi(argv[4]);
    assert(5<=m&&m<=85&&m%2==1&&(k==3||k==5)&&k<m);
    assert(lo>=1&&hi<=N-1+m+k);
    for(int i=0;i<=N;i++)J.set(i);
    for(int d=lo;d<=hi;d++){
        if(d<64)degree<1>(d);
        else if(d<128)degree<2>(d);
        else if(d<192)degree<3>(d);
        else if(d<256)degree<4>(d);
        else degree<5>(d);
        if(d%10==0)cerr<<d<<" "<<polynomials<<" "<<units<<" "<<valid<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout<<"summary "<<polynomials<<" "<<units<<" "<<weights<<" "<<aligned<<" "<<valid<<endl;
}
