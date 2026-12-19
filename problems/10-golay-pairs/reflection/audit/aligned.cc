// Audit of aligned differences via the lower half of the first selector.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
using Word=bitset<340>;
int m,N;
W mask,mon[340],tail[340];
U num=0,shortTests=0,largeTests=0,fit=0,hits=0;
U flip(U x){
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    U y=0;for(int i=0;i<64;i++){y=y*2+(x&1);x>>=1;}
    return y;
#endif
}
W mirror(W x){return ((W(flip(x))<<64)|flip(x>>64))>>(128-m);}
int ct(W x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int low(W x){return U(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
inline W window(W a,W b,int j){
    return j<m?((b<<j)^(a>>(m-j))):(a<<(j-m));
}
Word reverseWord(Word x,int d){
    Word a;for(int i=0;i<=d;i++)a[d-i]=x[i];return a;
}
string str(Word x){
    string s;for(int j=0;j<=N;j++)s+=x[j]?'1':'0';
    return s;
}
template<int K> struct Trial{
    int t,d,D,p[K],positions[2*K];
    // Inverse of Y modulo z^m via Y(z), Y(z^2), Y(z^4), ...
    inline W apply(W a)const{
        for(int r=1;r<m;r*=2){
            W s=0;
            for(int j=1;j<2*K;j++){
                int i=r*positions[j];
                if(i<m)s^=a<<i;
            }
            a^=s;
        }
        return a&mask;
    }
    void verify(int u,W a)const{
        const int s=N-D-2*u,L=d+2*u;
        if(s==t||s<1||s>=m||L<(m-1)/2)return;
        ++fit;
        Word U1,V,P,J,Y;
        for(int j=0;j<=N;j++)J[j]=1;
        for(int j=0;j<m;j++){
            U1[j]=(a>>j)&1;
            U1[N-j]=!U1[j];
        }
        for(int x:p){
            Y.flip(x);Y.flip(D-x);
            P[x+u]=1;
        }
        Word v=J^(Y<<(s+u));
        for(int j=0;j<=N;j++)if(v[j]){
            V[j]=1;
            v.flip(j);v.flip(j+s);
        }
        if(v.any()||((reverseWord(V,N)^V)!=J))return;
        Word A=U1&V,B=(U1^A)>>s;
        if((A^B)!=P||!A[0]||!B[0]||!A[L]||!B[L])return;
        if((A>>(L+1)).any()||(B>>(L+1)).any())return;
        if((A^(B<<s))!=U1||(A^(reverseWord(B,L)<<t))!=V)return;
        for(int k=1;k<=L;k++)
            if((((A>>k)&A).count()+((B>>k)&B).count())%2)return;
        cout<<"hit "<<m<<" "<<K<<" "<<s<<" "<<t<<" "<<L<<" 0 "<<d<<" "<<str(U1)<<" "<<str(V)<<endl;
        hits++;
    }
    inline W middle(W a)const{
        W b=mirror(a)^mask;
        W r=0;
        // Coefficients m,...,2m-1 of p U# + z^t p# U = p J + Y U.
        for(int j:p)r^=window(mask^a,mask^b,j)^window(a,b,D-j);
        return r&mask;
    }
    inline void test(){
        ++num;
        W b=0;
        for(int i=0;i<K;i++){
            positions[i]=p[i];positions[i+K]=D-p[i];
            b^=tail[p[i]];
        }
        W a=apply(b);
        int end=(N-D-1)/2;
        if(D+end>=m){
            ++largeTests;
            W x=middle(a);
            if(ct(x)==2){
                int l=low(x);
                int u=l+m-D;
                if(u>=1&&u<=end&&x==(mon[l]^mon[N-u-m]))verify(u,a);
            }
        }
        if(D+1<m){
            W delta=apply(mon[D+1]);
            for(int u=1;D+u<m&&u<=end;u++,delta=(delta<<1)&mask){
                ++shortTests;
                W r=a^delta;
                if(middle(r)==mon[N-u-m])verify(u,r);
            }
        }
    }
    template<int j> inline void choose(){
        if constexpr(j==K-1)test();
        else for(p[j]=p[j-1]+1;p[j]<=d-(K-1-j);++p[j])choose<j+1>();
    }
    void run(int x){
        D=x;p[0]=0;
        for(t=1;t<m&&D-t>=K-1;t++){
            d=D-t;p[K-1]=d;
            choose<1>();
        }
    }
};
int main(int argc,char**argv){
    assert(argc==5);
    m=atoi(argv[1]);N=2*m-1;
    int k=atoi(argv[2]),l=atoi(argv[3]),h=atoi(argv[4]);
    assert(5<=m&&m<=85&&m%2==1&&(k==3||k==5)&&k<m);
    assert(1<=l&&l<=h&&h<=N-3);
    mask=(W(1)<<m)-1;
    for(int j=0;j<m;j++){mon[j]=W(1)<<j;tail[j]=(mask<<j)&mask;}
    for(int D=l;D<=h;D++){
        if(k==3)Trial<3>().run(D);
        else Trial<5>().run(D);
        if(D%10==0)cerr<<D<<" "<<num<<" "<<shortTests<<" "<<fit<<" "<<hits<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout<<"summary "<<num<<" "<<shortTests<<" "<<largeTests<<" "<<fit<<" "<<hits<<endl;
}
