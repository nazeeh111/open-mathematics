// Enumerate S=P h, T=Q k, PQ=J_164. Bits ordered low coefficient first.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif
using W=uint64_t;
using B=__uint128_t;
static B mul(W a,W b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return B(vmull_p64(a,b));
#else
    B r=0;
    for(;b;b&=b-1) r^=B(a)<<__builtin_ctzll(b);
    return r;
#endif
}
static B prod(B a,B b){
    return mul(a,b)^((mul(a>>64,b)^mul(a,b>>64))<<64);
}
static B rev(B a,int d){
    B r=0;
    for(int i=0;i<=d;i++)r=(r<<1)|((a>>i)&1);
    return r;
}
static B base(B p,int d){
    return 1^rev((p^1)&((B(1)<<((d+1)/2))-1),d);
}
static B flip(int i,int d){return B(1)<<i | B(1)<<(d-i);}
static std::string hexstr(B x){
    std::string s;
    do{s+="0123456789abcdef"[x&15];x>>=4;}while(x);
    std::reverse(s.begin(),s.end());return s;
}
static std::mutex output;
struct Job{
    int d,e; B p,q,h0,k0,gdiv;
    Job(int swap,int a,int b,int u){
        B f=0x17ce7d,g=0x1b4e5b;
        if(swap)std::swap(f,g);
        gdiv=g;p=q=1;
        for(int i=0;i<4;i++){
            (i<a?p:q)=prod(i<a?p:q,f);
            (i<b?p:q)=prod(i<b?p:q,g);
        }
        for(int i=0;i<3;i++) (i<u?p:q)=prod(i<u?p:q,3);
        d=20*(a+b)+u;e=163-d;
        h0=base(q,e);k0=base(p,d);
        assert((h0^rev(h0,e))==q && (k0^rev(k0,d))==p);
    }
    void emit(W ix,B h,B s) const {
        // Solve the entire affine problem in the 82 independent coordinates.
        B piv[82]={},val[82]={},ker[64];int n=0;
        for(int j=d/2;j>=0;j--){
            B v=j?flip(j,d):k0;
            B r=(prod(h,v)^(s&prod(q,v)))&((B(1)<<82)-1);
            while(r){
                int i=W(r)?__builtin_ctzll(r):64+__builtin_ctzll(r>>64);
                if(!piv[i]){piv[i]=r;val[i]=v;break;}
                r^=piv[i];v^=val[i];
            }
            if(r)continue;
            if(j){ker[n++]=v;continue;}
            std::lock_guard<std::mutex> guard(output);
            for(W t=0;t<(W(1)<<n);t++){
                if(t)v^=ker[__builtin_ctzll(t)];
                std::cout<<ix<<" "<<hexstr(h)<<" "<<hexstr(v)<<"\n";
            }
        }
    }
    W run(W start,W end) const{
        B h=h0;
        for(W z=start^(start>>1);z;z&=z-1) h^=flip(1+__builtin_ctzll(z),e);
        auto rem=[&](B z){
            for(int i=e;i>=20;i--)if((z>>i)&1)z^=gdiv<<(i-20);
            return W(z);
        };
        W residue=rem(h),delta[44];
        for(int j=1;j<=e/2;j++)delta[j]=rem(flip(j,e));
        W hit=0;
        W v[56];
        for(int j=1;j<=d/2;j++)v[j]=prod(q,flip(j,d));
        W rhs=prod(q,k0);
        for(W x=start;x<end;x++){
            if(x!=start){
                int j=1+__builtin_ctzll(x);
                h^=flip(j,e);residue^=delta[j];
            }
            if(!residue)continue;
            // At even e, h(1)=1 is required. Exact gcd excludes the
            // repeating/complementary halves by excluding g | h.
            if(!(e%2) && !__builtin_parityll(W(h)^W(h>>64)))continue;
            B s=prod(p,h);
            W piv[64]={};
            for(int j=d/2;j>0;j--){
                W col=W(h)<<j;
                if(d-j<64 && 2*j!=d)col^=W(h)<<(d-j);
                col^=W(s)&v[j];
                while(col){
                    int i=__builtin_ctzll(col);
                    W prev=piv[i];
                    if(!prev){piv[i]=col;break;}
                    col^=prev;
                }
            }
            W col=W(mul(h,k0))^(W(s)&rhs);
            while(col){
                W prev=piv[__builtin_ctzll(col)];
                if(!prev)break;
                col^=prev;
            }
            if(!col){hit++;emit(x,h,s);}
        }
        return hit;
    }
};
int main(int argc,char**argv){
    if(argc!=8){std::cerr<<"swap a b u start end threads\n";return 1;}
    int sw=atoi(argv[1]),a=atoi(argv[2]),b=atoi(argv[3]),u=atoi(argv[4]);
    W start=std::stoull(argv[5]),end=std::stoull(argv[6]);
    int threads=atoi(argv[7]);
    assert((sw==0||sw==1)&&(u==1||u==2)&&((a==4&&(b==1||b==0))||(a==3&&b==1)));
    Job job(sw,a,b,u);
    assert(threads>0&&start<end&&end<=(W(1)<<(job.e/2)));
    std::atomic<W> next(start),hits(0);
    std::vector<std::thread> pool;
    for(int i=0;i<threads;i++)pool.emplace_back([&]{
        constexpr W block=1<<17;
        for(;;){
            W x=next.fetch_add(block);
            if(x>=end)break;
            hits+=job.run(x,std::min(end,x+block));
        }
    });
    for(auto &t:pool)t.join();
    std::cerr<<hexstr(job.p)<<" "<<hexstr(job.q)<<" "<<start<<" "<<end<<" "<<hits<<"\n";
}
