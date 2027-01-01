// Reconstruct the component at primitive roots from the changes on triples.
// All tests here are necessary conditions, evaluated over prime fields.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
static void need(bool x){if(!x){cerr<<"check failed\n";exit(2);}}
template<int N> using Word=array<int,N>;
template<int N> struct Circle{
    static constexpr int M=N*24/37;
    static constexpr int D=N/37;
    static_assert(N==111||N==333);
    // For every orbit of frequencies under negation and multiplication
    // by h, use the order k,hk,h^2 k,-k,-hk,-h^2 k.
    int h,freq[M],v[333],inv[31000],p,c;
    int root[N][M];
    Circle(int h,int p,int w,int c):h(h),p(p),c(c){
        need(0<=c&&c<N&&c*h%N==c&&3*c%N==0);
        need(h*h%N*h%N==1&&h%37!=1);
        int n=0;
        for(int i=1;i<N;i++)if(gcd(i,N)==1){
            int j=i*h%N,k=j*h%N;
            if(i<min({j,k,N-i,N-j,N-k})){
                for(int t:{i,j,k,N-i,N-j,N-k})freq[n++]=t;
            }
        }
        need(n==M);
        inv[1]=1;
        for(int i=2;i<p;i++)inv[i]=p-p/i*inv[p%i]%p;
        for(int i=1;i<p;i++)need(i*inv[i]%p==1);
        int x=1;
        for(int i=0;i<N;i++){
            v[i]=x;
            for(int j=0;j<333/N;j++)x=x*w%p;
            need((x==1)==(i==N-1));
        }
        for(int i=0;i<N;i++)for(int j=0;j<M;j++)root[i][j]=v[i*freq[j]%N];
    }
    int red(int64_t x) const {int t=x%p;return t<0?t+p:t;}
    // 1 = allowed by the test, 0 = impossible, -1 = singular.
    int test(const Word<N>& z,Word<N>& out) const{
        int a[M]{},b[M];
        for(int i=0;i<N;i++)if(z[i]){
            int u=z[i];
            for(int j=0;j<M;j++)a[j]+=u*root[i][j];
        }
        // The l-th image uses exp(k*l*c) times the frequency h^l*k.
        if(c)for(int i=0;i<M;i++)a[i]=red(int64_t(a[i])*v[freq[i]*(i%3)*c%N]);
        for(int i=0;i<M;i+=6){
            int e=red(a[i]-a[i+1]),f=red(a[i]-a[i+2]);
            int u=red(a[i+3]-a[i+4]),v=red(a[i+3]-a[i+5]);
            int d=red(u*f-v*e);
            int n=red(e*f%p*(u-v)),m=red(u*v%p*(f-e));
            if(!d)return (m||n)?0:-1;
            b[i]=n*inv[d]%p;b[i+3]=m*inv[d]%p;
            b[i+1]=red(b[i]-e);b[i+2]=red(b[i]-f);
            b[i+4]=red(b[i+3]-u);b[i+5]=red(b[i+3]-v);
        }
        if(c)for(int i=0;i<M;i++)b[i]=red(b[i]*v[(N-freq[i]*(i%3)*c%N)%N]);
        for(int k=0;k<N;k++){
            int j=k/37,r=k%37;
            int i=r*D+j;
            int64_t s=0;
            for(int l=0;l<M;l++)s+=b[l]*root[i?N-i:0][l];
            int t=red(s);if(t>p/2)t-=p;
            if(abs(t)>432 || t%(N/111))return 0;
            if(r&&(t-out[j])%37)return 0;
            out[i]=t;
        }
        for(int i=0;i<N;i++){
            if((out[i]-out[(i+N/3)%N])%D)return 0;
            int t=out[i]-out[(i+N/3)%N]-out[(i+D)%N]+out[(i+D+N/3)%N];
            if(t%N||abs(t)>666)return 0;
        }
        return 1;
    }
};
template<int N> struct Screen{
    vector<Circle<N>> list;
    void init(int h,int c=0){
        list.reserve(5);
        for(auto [p,z]:{pair{30637,29},pair{26641,96},pair{21313,24},pair{17317,13},pair{15319,5}})
            list.emplace_back(h,p,z,c);
    }
    int test(const Word<N>& z,Word<N>& out)const{
        for(const auto& field:list){
            int r=field.test(z,out);
            if(r>=0)return r;
        }
        return -1;
    }
};
