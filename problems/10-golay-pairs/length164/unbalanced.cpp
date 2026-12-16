// Exact high-valuation search for length 164. Independent of split.cpp.
// The first selector S=P*h has more than four nonlinear factors, counted
// with multiplicity. Every product below needs only coefficients 0..81.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

namespace {
using W=std::uint64_t;
using B=__uint128_t;
constexpr W F=0x17ce7d, G=0x1b4e5b;
constexpr B bit(int i){return B(1)<<i;}
constexpr B mask(int size){return bit(size)-1;}
constexpr B low82=mask(82);
B product64(W x,W y){
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return B(vmull_p64(x,y));
#else
    B p=0;
    while(x){p^=B(y)<<__builtin_ctzll(x);x&=x-1;}
    return p;
#endif
}
B product(W a,B b){
    return product64(a,b)^(product64(a,b>>64)<<64);
}
W rem(W a,W f){
    while(a>>20)a^=f<<(43-__builtin_clzll(a));
    return a;
}
int lead(B z){
    if(W(z))return __builtin_ctzll(W(z));
    return 64+__builtin_ctzll(W(z>>64));
}
std::string hex(B x){
    std::string out;
    do{out+="0123456789abcdef"[x&15];x>>=4;}while(x);
    return std::string(out.rbegin(),out.rend());
}
W rev(W x){
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    W r=0;for(int j=0;j<64;j++){r=(r<<1)|(x&1);x>>=1;}return r;
#endif
}
struct Counts {
    W primitive=0,skipped=0,expanded=0,records=0;
};
std::mutex lockOutput;
struct Job {
    const int a,b,u,d,e,hs,ks,L;
    const bool repeat;
    W q=1,hbase=1,remMask=0;
    B p=1,kbase,dirs[71],partners[71];
    struct State{W h,rem;};
    State inner[64];
    Job(int i,int j,int e1):a(i),b(j),u(e1),d(20*(i+j)+e1),e(163-d),
        hs((e-1)/2),ks((d-1)/2),L(hs>=20?hs-6:0),repeat(i>=2&&j>=2&&u==2) {
        assert(a>=1&&a<=4&&b>=1&&b<=4&&a+b>=5&&a+b<=7&&(u==1||u==2));
        auto include=[&](W f,int n,int total){
            for(int z=0;z<n;z++)p=product(f,p);
            for(int z=n;z<total;z++)q=product64(f,q);
        };
        include(3,u,3);include(F,a,4);include(G,b,4);
        assert((q>>e)==1&&hs<=30&&ks<=70);
        // h_0=1. The other lower positions are initially zero.
        for(int z=1;z<=hs;z++)if(q>>z&1)hbase|=W(1)<<(e-z);
        if(!(e&1)&&!__builtin_parityll(hbase))hbase|=W(1)<<(e/2);
        assert((hbase^(rev(hbase)>>(63-e)))==q&&__builtin_parityll(hbase));
        // k agrees with P in its lower half. All reflected entries are zero.
        kbase=p&mask(ks+1);
        if(!(d&1)&&!__builtin_parityll(W(kbase)^W(kbase>>64)))kbase|=bit(d/2);
        assert(__builtin_parityll(W(kbase)^W(kbase>>64)));
        dirs[0]=kbase;
        for(int z=1;z<=ks;z++)dirs[z]=bit(z)|(d-z<=81?bit(d-z):0);
        for(int z=0;z<=ks;z++)partners[z]=product(q,dirs[z]);
        if(a<4)remMask|=(W(1)<<20)-1;
        if(b<4)remMask|=((W(1)<<20)-1)<<20;
        if(L)for(int x=0;x<64;x++){
            W v=flip(W(x)<<L);
            inner[x]={v,residue(v)};
        }
    }
    W flip(W x)const{return (x<<1)^(rev(x)>>(64-e));}
    W residue(W h)const{return rem(h,F)^(rem(h,G)<<20);}
    bool exact(W r)const{
        constexpr W lo=(W(1)<<20)-1;
        return (a==4||(r&lo))&&(b==4||(r>>20));
    }
    // Eliminate in all 82 coordinates with preimages, then enumerate any kernel.
    void full(W h,B s,Counts& count)const{
        count.expanded++;
        B pivot[82]={},bits[82],kernel[70];int n=0;
        for(int j=ks;j>=0;j--){
            B v=(product(h,dirs[j])^(s&partners[j]))&low82;
            B z=j?bit(j-1):0;
            while(v){
                int i=lead(v);
                if(!pivot[i]){pivot[i]=v;bits[i]=z;break;}
                v^=pivot[i];z^=bits[i];
            }
            if(v)continue;
            if(j){kernel[n++]=z;continue;}
            if(n>29)throw std::runtime_error("large fiber requires review");
            for(W m=0;m<(W(1)<<n);m++){
                if(m)z^=kernel[__builtin_ctzll(m)];
                B lowK=((kbase>>1)&mask(ks))^z;
                if(repeat){
                    // T=J_82 is the regular default for every repeating S.
                    B kval=kbase;
                    for(B x=z;x;x&=x-1)kval^=dirs[1+lead(x)];
                    if((product(q,kval)&low82)==low82)continue;
                }
                std::lock_guard<std::mutex> lock(lockOutput);
                std::cout<<hex(h)<<' '<<hex(lowK)<<'\n';
                count.records++;
            }
        }
    }
    // A prefix direction extends to a polynomial including all reflected bits.
    B direction(W tag)const{
        B v=0;
        for(;tag;tag&=tag-1)v^=dirs[1+__builtin_ctzll(tag)];
        return v;
    }
    void run(W prefix,Counts& count)const{
        W h=hbase^flip(prefix);
        B s=product(h,p)&low82;
        W r=residue(h);
        if(!L){
            if(!exact(r))return;
            count.primitive++;
            full(h,s,count);
            return;
        }
        W pivot[25]={},tags[25],ker[24];
        int dim=0;
        for(int z=L;z>0;z--){
            W val=((h<<z)^(W(s)&(q<<z)))&W(mask(L+1));
            W tag=W(1)<<(z-1);
            while(val){
                int j=__builtin_ctzll(val);
                if(!pivot[j]){pivot[j]=val;tags[j]=tag;break;}
                val^=pivot[j];tag^=tags[j];
            }
            if(!val)ker[dim++]=tag;
        }
        // For L=24 a single word holds all remaining coefficients. For L=14
        // use a 64-coordinate projection and recover all columns on a hit.
        int n=ks-L+dim, width=std::min(64,81-L);
        W col[72],delta[6][72];
        for(int j=0;j<=n;j++){
            B v=j==n?kbase:(j<ks-L?dirs[ks-j]:direction(ker[j-(ks-L)]));
            B t=product(q,v);
            auto image=[&](W hv,B sv){
                return W((product(hv,v)^(sv&t))>>(L+1))&W(mask(width));
            };
            col[j]=image(h,s);
            for(int l=0;l<6;l++){
                W f=inner[1<<l].h;
                delta[l][j]=image(f,product(f,p));
            }
        }
        for(int t=0;t<64;t++){
            if(t){
                const W *diff=delta[__builtin_ctz(t)];
                for(int j=0;j<=n;j++)col[j]^=diff[j];
            }
            int ix=t^(t>>1);
            if(!exact(r^inner[ix].rem))continue;
            W hv=h^inner[ix].h;
            count.primitive++;
            if(a==3&&b==3&&u==2&&hv==1){count.skipped++;continue;}
            W piv[64]={};
            bool dependent=false;
            for(int z=0;z<n;z++){
                W v=col[z];
                while(v){
                    int j=__builtin_ctzll(v);
                    if(!piv[j]){piv[j]=v;break;}
                    v^=piv[j];
                }
                if(!v){dependent=true;if(repeat)break;}
            }
            if(repeat){
                if(!dependent)continue;
            }else{
                W v=col[n];
                while(v&&piv[__builtin_ctzll(v)])v^=piv[__builtin_ctzll(v)];
                if(v)continue;
            }
            full(hv,product(hv,p),count);
        }
    }
};
}
int main(int argc,char**argv){
    if(argc!=7){std::cerr<<"a b u start stop threads\n";return 1;}
    int a=std::stoi(argv[1]),b=std::stoi(argv[2]),u=std::stoi(argv[3]);
    W begin=std::stoull(argv[4]),end=std::stoull(argv[5]);
    int threads=std::stoi(argv[6]);
    Job job(a,b,u);
    assert(threads>0&&begin<end&&end<=(W(1)<<(job.L?job.L:job.hs)));
    std::atomic<W> next(begin);
    std::vector<std::thread> pool;
    Counts total;
    for(int i=0;i<threads;i++)pool.emplace_back([&]{
        Counts count;
        while(true){
            W p=next.fetch_add(512);
            if(p>=end)break;
            for(W j=p;j<std::min(end,p+512);j++)job.run(j,count);
        }
        std::lock_guard<std::mutex> lock(lockOutput);
        total.primitive+=count.primitive;total.skipped+=count.skipped;
        total.expanded+=count.expanded;total.records+=count.records;
    });
    for(auto&t:pool)t.join();
    std::cerr<<a<<" "<<b<<" "<<u<<" "<<begin<<" "<<end<<" "<<total.primitive
             <<" "<<total.skipped<<" "<<total.expanded<<" "<<total.records<<"\n";
}
