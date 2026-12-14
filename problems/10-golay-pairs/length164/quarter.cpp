// Accelerated search of the four remaining balanced Golay selector branches.
#define main split_reference_main
#include "split.cpp"
#undef main
#include <chrono>
#include <array>
#include <algorithm>
#include <cstring>
#include <cstdio>
#include <iomanip>
using std::array;
using U=uint32_t;
#if defined(__ARM_NEON)
#include <arm_neon.h>
using Vec=uint32x4_t;
static inline Vec smaller(Vec a,Vec b){return vminq_u32(a,b);}
static inline bool any_zero(Vec a){return vminvq_u32(a)==0;}
static inline Vec splat(U a){return vdupq_n_u32(a);}
#else
using Vec=uint32_t __attribute__((vector_size(16)));
static inline Vec smaller(Vec a,Vec b){return (a<b)?a:b;}
static inline bool any_zero(Vec a){return a[0]==0||a[1]==0||a[2]==0||a[3]==0;}
static inline Vec splat(U a){return Vec{a,a,a,a};}
#endif
#ifndef FIX
#define FIX 34
#endif
constexpr int top=FIX;
constexpr int inner=40-FIX;
constexpr int groups=(1<<inner)/8;
static inline W lift39(W j){
    // Scatter 39 independent bits, inserting bit 38 (position 39 of h).
    W spread=(j&((W(1)<<38)-1)) ^ ((j>>38)<<39);
    return spread ^ (W(__builtin_parityll(spread & 0x6666666666ULL))<<38);
}
static_assert(top>=24&&top<=36);
constexpr B lower=(B(2)<<top)-1;
static inline U cut(B a){return U(a>>(top+1));}
static inline W reverse64(W n){
#if defined(__clang__)
    return __builtin_bitreverse64(n);
#else
    return W(rev(n,63));
#endif
}
static inline U rem20(B h,U g){
    for(int i=81;i>=20;i--)if((h>>i)&1)h^=B(g)<<(i-20);
    return U(h);
}
static inline B hd(W i){return (B(reverse64(i))<<17)^(i<<1);}
static inline B kd(W i){return (B(reverse64(i))<<18)^(i<<1);}
struct Col {
    Vec lanes;
    U delta[inner-3];
};
static inline Vec four(U x,U a,U b){return {x,x^a,x^b,x^a^b};}
struct Info {
    W passed=0,valid=0,counts[42]={};
    void add(const Info &other){
        passed+=other.passed;valid+=other.valid;
        for(int i=0;i<=41;i++)counts[i]+=other.counts[i];
    }
};
// min(y,y xor x) clears the highest nonzero bit of x from y.
template<int i,int n> __attribute__((always_inline)) inline void reduce(Vec (&v)[n]){
    if constexpr(i<n-1){
        const Vec x=v[i];
#pragma clang loop unroll(full)
        for(int j=i+1;j<n;j++) v[j]=smaller(v[j],v[j]^x);
        reduce<i+1>(v);
    }
}
struct Search : Job{
    U f,g;
    bool fourth;
    B offset;
    B vp[inner+1],dq[inner]; U tv[inner+1];
    Col fixed[inner+1]; int turns[groups+1];
    Search(int sw,int a):Job(sw,a,4-a,2),f(sw?0x1b4e5b:0x17ce7d),g(sw?0x17ce7d:0x1b4e5b),fourth(a==4){
        assert(d==82&&e==81);
        offset=p & ~((B(2)<<40)-1);
        if(!__builtin_parityll(W(offset)^W(offset>>64))) offset^=B(1)<<41;
        assert((offset^rev(offset,82))==p);
        for(int i=0;i<inner-1;i++)dq[i]=hd(lift39(W(1)<<(top+i)));
        for(int i=0;i<=inner;i++){
            vp[i]=(i==inner?offset:kd(W(1)<<(top+i)));
            tv[i]=cut(prod(q,vp[i]));
            fixed[i]=build(0,0,vp[i],tv[i]);
        }
        for(int r=1;r<groups;r++)turns[r]=__builtin_ctz(r);
        turns[groups]=0;
    }
    inline Col build(B h,B s,B v,U t)const{
        auto image=[&](B b){return cut(prod(b,v))^(cut(prod(p,b))&t);};
        Col c{};
        c.lanes=four(cut(prod(h,v))^(cut(s)&t),image(dq[inner-3]),image(dq[inner-2]));
        for(int j=0;j<inner-3;j++)c.delta[j]=image(dq[j]);
        return c;
    }
    __attribute__((noinline)) void hit(W prefix,int r,Vec v,Info& info)const{
        for(int i=0;i<4;i++)if(!v[i]){
            info.passed++;
            W index=lift39(prefix|(W(r^(r>>1))<<top)|(W(i)<<37));
            B h=h0^hd(index);
            if(!rem20(h,g)||(!fourth&&!rem20(h,f)))continue;
            info.valid++;
            emit(index,h,prod(p,h));
        }
    }
    template<int n> __attribute__((noinline)) void batch(const Col* cols,W prefix,Info& info) const{
        Vec v[n];
        array<array<U,n>,(inner-3)> deltas{};
        for(int i=0;i<n;i++){
            v[i]=cols[i].lanes;
            for(int j=0;j<inner-3;j++)deltas[j][i]=cols[i].delta[j];
        }
#pragma clang loop unroll(disable)
        for(int r=0;r<groups;r++){
            Vec y[n];
#pragma clang loop unroll(full)
            for(int i=0;i<n;i++)y[i]=v[i];
            reduce<0>(y);
            if(__builtin_expect(any_zero(y[n-1]),false))hit(prefix,r,y[n-1],info);
            const auto &delta=deltas[turns[r+1]];
#pragma clang loop unroll(full)
            for(int i=0;i<n;i++)v[i]^=splat(delta[i]);
        }
    }
    __attribute__((noinline)) void fallback(int n,const Col* cols,W prefix,Info& info)const{
        Vec v[42],y[42];
        for(int i=0;i<n;i++)v[i]=cols[i].lanes;
        for(int r=0;r<groups;r++){
            for(int i=0;i<n;i++)y[i]=v[i];
            for(int i=0;i<n-1;i++)for(int j=i+1;j<n;j++)y[j]=smaller(y[j],y[j]^y[i]);
            if(any_zero(y[n-1]))hit(prefix,r,y[n-1],info);
            if(r+1<groups)for(int i=0;i<n;i++)v[i]^=splat(cols[i].delta[turns[r+1]]);
        }
    }
    void runprefix(W prefix,Info&info)const{
        B h=h0^hd(lift39(prefix)),s=prod(p,h);
        W piv[top+1]={},val[top+1],ker[top];
        int n=0;
        for(int i=top;i>0;i--){
            W x=(((W(h)<<i)^(W(s)&(W(q)<<i)))&W(lower));
            W v=W(1)<<(i-1);
            while(x){
                int j=__builtin_ctzll(x);
                if(!piv[j]){piv[j]=x;val[j]=v;break;}
                x^=piv[j];v^=val[j];
            }
            if(!x)ker[n++]=v;
        }
        info.counts[n]++;
        Col cols[42];
        for(int j=0;j<n;j++){
            B t=kd(ker[j]);
            cols[j]=build(h,s,t,cut(prod(q,t)));
        }
        for(int i=0;i<=inner;i++){
            cols[i+n]=fixed[i];
            cols[i+n].lanes^=splat(cut(prod(h,vp[i]))^(cut(s)&tv[i]));
        }
#define CASE(N) case N:batch<inner+1+N>(cols,prefix,info);break
        switch(n){
            CASE(0);CASE(1);CASE(2);CASE(3);CASE(4);CASE(5);CASE(6);CASE(7);CASE(8);CASE(9);CASE(10);
            default:fallback(n+inner+1,cols,prefix,info);
        }
#undef CASE
    }
};
int main(int argc,char**argv){
    if(argc!=6){std::cerr<<"swap a prefix_start prefix_end threads\n";return 1;}
    int sw=atoi(argv[1]),a=atoi(argv[2]),threads=atoi(argv[5]);
    W start=std::stoull(argv[3]),end=std::stoull(argv[4]);
    assert((sw==0||sw==1)&&a==4&&threads>0&&start<end&&end<=(W(1)<<top));
    Search job(sw,a);Info info;
    auto when=std::chrono::steady_clock::now();
    std::atomic<W> next(start);
    std::vector<std::thread> pool;
    for(int i=0;i<threads;i++)pool.emplace_back([&]{
        constexpr W block=2048;Info part;
        for(;;){
            W x=next.fetch_add(block);
            if(x>=end)break;
            for(W j=x;j<std::min(x+block,end);j++)job.runprefix(j,part);
        }
        std::lock_guard<std::mutex> guard(output);info.add(part);
    });
    for(auto &t:pool)t.join();
    double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-when).count();
    std::cerr<<sw<<" "<<a<<" "<<top<<" "<<start<<" "<<end<<" "<<info.passed<<" "<<info.valid;
    for(int i=0;i<=top;i++)std::cerr<<" "<<info.counts[i];
    std::cerr<<"\n"<<(end-start)*(1<<(inner-1))/1e6/elapsed<<" M/s\n";
}
