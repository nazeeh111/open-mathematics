// Recovery from the positions of a sparse symmetric difference.
// The first half of the transversal fixes its other half.
// Usage: series m weight first_d last_d [low|high|both]
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif
namespace series {
using std::cout;
using std::cerr;
using std::endl;
using U=uint64_t;
using W=__uint128_t;
using B=std::bitset<640>;
inline W carry(U x,U y){
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO) && !defined(PORTABLE)
    return W(vmull_p64(x,y));
#else
    W a=0;
    while(x){a^=W(y)<<__builtin_ctzll(x);x&=x-1;}
    return a;
#endif
}
inline U rev(U x){
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    U y=0;for(int i=0;i<64;i++){y=(y<<1)|(x&1);x>>=1;}
    return y;
#endif
}
inline W revW(W x){return (W(rev(x))<<64)|rev(U(x>>64));}
inline int first(W x){assert(x);return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
inline W coord(int j){return j<128?W(1)<<j:0;}
inline W left(W x,int j){return j<128?x<<j:0;}
struct Triple{
    U a,b,c;
    Triple operator^(const Triple& t)const{return {a^t.a,b^t.b,c^t.c};}
};
Triple basis[640],interval[640];
inline Triple horner(Triple y,Triple b,U u){
    U a0=carry(u,b.a);
    W t=carry(y.b,a0);
    U a1=carry(u,b.b^U(t)^U(carry(y.a,a0)>>64));
    U a2=carry(u,b.c^U(t>>64)^U(carry(y.c,a0))^U(carry(y.b,a1))^U(carry(y.a,a1)>>64));
    return {a0,a1,a2};
}
// Inverse modulo z^64. After j iterations y^(2^j) is 1 modulo z^(2^j).
inline U inverse(U y){
    U t=y;
    for(int j=1;j<6;j++){y=carry(y,y);t=carry(t,y);}
    return t;
}
inline W inverseWide(Triple y,U u){
    W square=carry(u,u);
    return carry(y.a,U(square)) ^ ((carry(y.b,U(square))^carry(y.a,U(square>>64)))<<64);
}
int m,N,k;
W mask;
bool low,high;
U count=0,shorter=0,reconstruct=0,good=0,tests=0;
B J;
B mirror(const B& p,int d){
    B x;for(int i=0;i<=d;i++)x[d-i]=p[i];return x;
}
B mul(const B& p,const B& q,int n){
    B x;
    for(int i=0;i<=n;i++)if(q[i])x^=p<<i;
    return x;
}
std::string word(const B& p){
    std::string s;
    for(int j=0;j<=N;j++)s.push_back('0'+p[j]);
    return s;
}
struct Search{
    int d,i,j,l;
    void verify(int t,int alpha,W bottom)const{
        ++reconstruct;
        B p;
        for(int q:{0,i,d})p.set(q);
        if(k==5){p.set(j);p.set(l);}
        int D=d+t,e=D-alpha,f=N+alpha;
        B u=B(U(bottom))^(B(U(bottom>>64))<<64);
        u^=(J>>(m))<<m;
        for(int q=0;q<m;q++)if(u[q])u.flip(N-q);
        B Y=p^(mirror(p,d)<<t);
        B error=mul(Y,u,N)^mul(J,p,d)^(B(1)<<e)^(B(1)<<f);
        assert((error&J).none());
        if(error.any()){assert(D>N+1);return;}
        assert(e!=f);
        int a0=std::min(e,f),r=std::abs(e-f);
        B b=((p<<(N-a0))^(u<<(f-a0)));
        // z^(N-a0) P = z^(f-a0) U + (1+z^r) b, b is the second row.
        B raw=b;
        for(int x=r;x<640;x*=2)b^=b<<x;
        if((b>>(N+1)).any()||(b^(b<<r))!=raw||b.none())return;
        B a=u^b;
        if((a&b).any()||!a[0]||!u[N-t]||(u>>(N-t+1)).any())return;
        int s=0;while(s<=N&&!b[s])s++;
        int L=N-s-t;
        if(s<=0||s>=m||L<(m-1)/2||!a[L]||(a>>(L+1)).any()||!b[N-t])return;
        b>>=s;
        int beta=d-L-alpha;
        if(alpha==beta){if(alpha>=0)return;}
        else if(std::min(alpha,beta)!=0)return;
        if((mul(a,mirror(a,L),L)^mul(b,mirror(b,L),L))!=(B(1)<<L))return;
        ++good;
        B v=a^(mirror(b,L)<<t);
        cout<<"hit "<<m<<" "<<k<<" "<<s<<" "<<t<<" "<<L<<" "<<beta-alpha<<" "<<d<<" "<<word(u)<<" "<<word(v)<<endl;
    }
    void run(){
        Triple pr=interval[0]^interval[i]^interval[d];
        Triple p=basis[0]^basis[i]^basis[d];
        if(k==5){pr=pr^interval[j]^interval[l];p=p^basis[j]^basis[l];}
        for(int t=1;t<m&&d+t<=N+m+k;t++){
            int D=d+t;
            if(!high&&D>N-3)break;
            ++count;
            Triple y=p^basis[t]^basis[D-i]^basis[D];
            if(k==5)y=y^basis[D-j]^basis[D-l];
            U u=inverse(y.a);
            Triple z=horner(y,pr,u);
            W bottom=(W(z.a)|W(z.b)<<64)&mask;
            W top=((W(z.b)|W(z.c)<<64)>>(m>64?m-64:0));
            if(m<=64)top=(W(z.a)|W(z.b)<<64)>>m;
            W E=(top^(revW(bottom)>>(128-m))^mask)&mask;
            W H=inverseWide(y,u);
            if(E){
                int g=m+first(E),a,b;
                // e=D-alpha, f=N+alpha, e+f=D+N.
                // If both are in the upper half, g=min(e,f).
                // The only reversal of their order has alpha=0 and D>N.
                if(D>N&&g==N){a=0;b=D;}
                else{a=D-g;b=N+a;}
                if(b>g&&((a<0&&low)||(a>=0&&high)) &&
                   (a<=0||g<N) && (a>=0||b-g<m) &&
                   (((left(H,g-m)^left(H,b-m))&mask)==E)){
                    ++tests;
                    verify(t,a,bottom);
                }
            }
            if(low&&D+1<m){
                // Here e<m is possible only for an aligned difference.
                // Then f>m-1, s=N-D-2u<m and m-e<=u.
                int firstU=std::max(1,(N-D-m+2)/2);
                int lastU=std::min(m-1-D,(N-D-1)/2);
                for(int j0=firstU;j0<=lastU;j0++){
                    int e=D+j0,f=N-j0;
                    assert(e<m&&N-e<128&&f>=m);
                    ++shorter;
                    W change=(H<<e)&mask;
                    W add=(H>>(m-e))^(H<<(f-m))^(revW(change)>>(128-m));
                    if((add&mask)==E){++tests;verify(t,-j0,bottom^change);}
                }
            }
        }
    }
};
int program(int argc,char**argv){
    assert(argc==5||argc==6);
    m=std::atoi(argv[1]);N=2*m-1;k=std::atoi(argv[2]);
    int l=std::atoi(argv[3]),h=std::atoi(argv[4]);
    assert(5<=m&&m<=85&&m%2==1&&(k==3||k==5)&&k<m);
    assert(l>=1&&l<=h&&h<=N-1+m+k);
    std::string w=argc==5?"both":argv[5];
    low=(w=="low"||w=="both");high=(w=="high"||w=="both");
    assert(low||high);
    mask=(W(1)<<m)-1;
    for(int i=0;i<=N;i++)J.set(i);
    for(int i=191;i>=0;i--){
        if(i<64)basis[i].a=U(1)<<i;
        else if(i<128)basis[i].b=U(1)<<(i-64);
        else basis[i].c=U(1)<<(i-128);
        interval[i]=basis[i]^interval[i+1];
    }
    for(int d=l;d<=h;d++){
        Search s{d,0,0,0};
        for(s.i=1;s.i<d;s.i++){
            if(k==3)s.run();
            else for(s.j=s.i+1;s.j<d;s.j++)for(s.l=s.j+1;s.l<d;s.l++)s.run();
        }
        if(d%5==0)cerr<<d<<" "<<count<<" "<<reconstruct<<" "<<good<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout<<"summary "<<count<<" "<<shorter<<" "<<tests<<" "<<reconstruct<<" "<<good<<endl;
    return 0;
}
}
int main(int argc,char**argv){return series::program(argc,argv);}
