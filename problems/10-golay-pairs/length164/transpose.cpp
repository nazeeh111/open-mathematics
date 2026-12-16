// Balanced length 164, independent traversal by the OTHER mask.
// The 40-bit label is T[1..40], low first. k is recovered by series division.
// No phase restriction on S. Only the gcd of S is imposed before emitting a pair.
// With T=J/5 the large known fiber is counted and omitted outside this code.
#include <algorithm>
#include <atomic>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#if defined(__ARM_NEON)
#include <arm_neon.h>
#endif
namespace {
using U=std::uint32_t;
using W=std::uint64_t;
using B=__uint128_t;
constexpr B bit(int k){ return B(1)<<k; }
constexpr B mask(int k){ return bit(k)-1; }
#ifndef CUT
#define CUT 33
#endif
constexpr int cut=CUT, tail=40-cut, batch=1<<(tail-2);
static_assert(31<=cut && cut<=36);
std::mutex guard;
std::string display(B v) {
    std::string r;
    do {r.push_back("0123456789abcdef"[v%16]);v>>=4;} while (v);
    return std::string(r.rbegin(),r.rend());
}
W reverse(W x) {
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    W t=0;
    for(int i=0;i<64;i++){t=(t<<1)|(x&1);x>>=1;}
    return t;
#endif
}
B backwards(B x){return (B(reverse(W(x)))<<64)|reverse(W(x>>64));}
B wide(W a,W b){
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return B(vmull_p64(a,b));
#else
    B r=0;for(;a;a&=a-1)r^=B(b)<<__builtin_ctzll(a);return r;
#endif
}
B times(B a,B b) {
    B t=wide(W(a),W(b));
    return t^((wide(W(a>>64),W(b))^wide(W(a),W(b>>64)))<<64);
}
B mirror_change(W x,int span){
    // Coefficient j+1 and its partner at span-j-1.
    return (B(x)<<1) | (B(reverse(x))<<(span-64));
}
bool multiple(B a,U b){
    for(int k=82;k>=20;k--)if(a&bit(k))a^=B(b)<<(k-20);
    return a==0;
}
#if defined(__ARM_NEON)
using Pack=uint32x4_t;
inline Pack splat(U t){return vdupq_n_u32(t);}
inline Pack clear(Pack x,Pack row){return vminq_u32(x,x^row);}
inline bool needs_check(Pack a){return vminvq_u32(a)==0;}
#else
using Pack=U __attribute__((vector_size(16)));
inline Pack splat(U t){return Pack{t,t,t,t};}
inline Pack clear(Pack x,Pack row){Pack b=x^row;return (x<b)?x:b;}
inline bool needs_check(Pack a){return !(a[0]&&a[1]&&a[2]&&a[3]);}
#endif
inline U window(B x){return U(x>>(cut+1));}
struct Word {
    B k,t;
    Word operator^(Word b) const{return {k^b.k,t^b.t};}
};
struct Statistics {
    W labels=0,projected=0,live=0,skipped=0,emitted=0;
    W dimension[cut+1]={};
    void add(Statistics s){
        labels+=s.labels;projected+=s.projected;live+=s.live;
        skipped+=s.skipped;emitted+=s.emitted;
        for(int j=0;j<=cut;j++)dimension[j]+=s.dimension[j];
    }
};
struct Picture {
    Pack value;
    U toggle[tail-2];
};
template<int j,int n> inline __attribute__((always_inline))
void eliminate(Pack *m) {
    if constexpr(j>0){
        const Pack p=m[j];
#pragma clang loop unroll(full)
        for(int i=0;i<j;i++)m[i]=clear(m[i],p);
        eliminate<j-1,n>(m);
    }
}
struct Census {
    const U f,g;
    const bool mixed;
    B p=5,q=3,hbase,exception;
    Word baseline,table[5][256],increments[tail];
    B fixed[tail+1];U partial[tail+1];Picture image[tail+1];
    int gray[batch+1];
    Census(int a,int sw):f(sw?0x1b4e5b:0x17ce7d),g(sw?0x17ce7d:0x1b4e5b),mixed(a==3) {
        for(int i=0;i<4;i++){
            p=times(p,i<a?f:g);
            q=times(q,i<a?g:f);
        }
        assert(p>>82==1&&q>>81==1);
        exception=mixed?0:times(times(f,f),times(f,f));
        // Both h and k are represented with their actual low halves.
        hbase=q&mask(41);
        W inverse=1;
        for(int j=1;j<=40;j++)if(times(q,inverse)&bit(j))inverse|=W(1)<<j;
        assert((times(q,inverse)&mask(41))==1);
        B high=(backwards((p^inverse)&mask(41))>>45);
        B k0=inverse|high;
        if(!__builtin_parityll(W(k0)^W(k0>>64)))k0|=bit(41);
        assert((k0^(backwards(k0)>>45))==p);
        assert((hbase^(backwards(hbase)>>46))==q);
        baseline={k0,times(k0,q)};
        assert((baseline.t&mask(41))==1);
        for(int i=0;i<5;i++)for(int j=0;j<256;j++){
            W z=wide(W(j)<<(8*i),inverse)&mask(40);
            B k=mirror_change(z,82);
            table[i][j]={k,times(k,q)};
            assert((table[i][j].t & mask(41))==B(j)<<(1+8*i));
        }
        for(int j=0;j<tail;j++)increments[j]=change(W(1)<<(cut+j));
        for(int j=0;j<=tail;j++){
            B v=j==0?hbase:mirror_change(W(1)<<(cut+j-1),81);
            fixed[j]=v;partial[j]=window(times(p,v));
            image[j]=column({0,0},v,partial[j]);
        }
        gray[0]=gray[batch]=0;
        for(int j=1;j<batch;j++)gray[j]=__builtin_ctz(j);
    }
    inline Word change(W label)const{
        Word z={0,0};
        for(int j=0;j<5;j++)z=z^table[j][(label>>(8*j))%256];
        return z;
    }
    // All affine h solutions for a surviving k, using the actual coefficient
    // equations and substituting h_j+h_{81-j}=q_j. No prefix pivots reused.
    void complete(W label, Statistics &stats)const{
        Word z=baseline^change(label);
        assert(((z.t>>1)&mask(40))==label);
        if(!multiple(z.k,f)&&(!mixed||!multiple(z.k,g)))stats.live++;
        if(z.k==exception){stats.skipped++;return;}
        B rhs=times(hbase,z.k)^(z.t&times(p,hbase));
        B rk=backwards(z.k),rp=backwards(p);
        W pivot[41]={};
        for(int i=0;i<82;i++){
            bool in=bool(z.t&bit(i));
            B row=(rk^(in?rp:0))>>(127-i);
            // A dot product with h at positions 0,...,81.
            W u=W(((row>>1)^(backwards(row)>>47))&mask(40));
            W eq=(u<<1)|W((rhs>>i)&1);
            while(eq>1){
                int j=63-__builtin_clzll(eq);
                if(!pivot[j]){pivot[j]=eq;break;}
                eq^=pivot[j];
            }
            if(eq==1)return;
        }
        W choices[40];int d=0;
        for(int j=1;j<=40;j++)if(!pivot[j])choices[d++]=W(1)<<j;
        if(d>24)throw std::runtime_error("large homogeneous kernel");
        W base=1;
        for(W l=0;l<(W(1)<<d);l++){
            if(l)base^=choices[__builtin_ctzll(l)];
            W x=base;
            for(int j=1;j<=40;j++)if(__builtin_parityll(pivot[j]&x))x|=W(1)<<j;
            B h=hbase^mirror_change(x>>1,81);
            if(multiple(h,g)||(mixed&&multiple(h,f)))continue;
            assert(((times(h,z.k)^(times(h,p)&z.t))&mask(82))==0);
            std::lock_guard<std::mutex> lock(guard);
            std::cout<<label<<' '<<display(z.k)<<' '<<display(h)<<'\n';
            stats.emitted++;
        }
    }
    inline Picture column(Word z,B h,U windowS)const {
        auto eval=[&](Word w){return window(times(w.k,h))^(window(w.t)&windowS);};
        U v=eval(z),a=eval(increments[tail-2]),b=eval(increments[tail-1]);
        Picture c{{v,v^a,v^b,v^a^b},{}};
        for(int j=0;j<tail-2;j++)c.toggle[j]=eval(increments[j]);
        return c;
    }
    __attribute__((noinline)) void inspect(W lo,int gindex,Pack v,Statistics &st)const {
        for(int k=0;k<4;k++)if(!v[k]){
            st.projected++;
            complete(lo|(W(gindex^(gindex>>1))<<cut)|(W(k)<<38),st);
        }
    }
    template<int n> __attribute__((noinline))
    void test(W lo,const Picture *cols,Statistics &st)const{
        Pack seeds[n];U flips[tail-2][n];
        for(int j=0;j<n;j++){
            seeds[j]=cols[j].value;
            for(int k=0;k<tail-2;k++)flips[k][j]=cols[j].toggle[k];
        }
#pragma clang loop unroll(disable)
        for(int i=0;i<batch;i++){
            Pack work[n];
#pragma clang loop unroll(full)
            for(int j=0;j<n;j++)work[j]=seeds[j];
            eliminate<n-1,n>(work);
            if(needs_check(work[0]))inspect(lo,i,work[0],st);
            auto which=flips[gray[i+1]];
#pragma clang loop unroll(full)
            for(int j=0;j<n;j++)seeds[j]^=splat(which[j]);
        }
    }
    void large(W lo,const Picture *cols,int count,Statistics &st)const{
        Pack seeds[41],work[41];
        for(int i=0;i<count;i++)seeds[i]=cols[i].value;
        for(int i=0;i<batch;i++){
            for(int j=0;j<count;j++)work[j]=seeds[j];
            for(int j=count-1;j>0;j--)
                for(int k=0;k<j;k++)work[k]=clear(work[k],work[j]);
            if(needs_check(work[0]))inspect(lo,i,work[0],st);
            for(int j=0;j<count;j++)seeds[j]^=splat(cols[j].toggle[gray[i+1]]);
        }
    }
    void scan(W lo,Statistics &st)const{
        Word z=baseline^change(lo);
        W basis[cut]={},nulls[cut];
        int size=0;
        // The coefficient at i gives k_{i-j} + T_i p_{i-j} on h_j.
        // Eliminate rows, then back-substitute the free coordinates.
        W rk=reverse(W(z.k)),rp=reverse(W(p)),t=W(z.t);
        for(int i=1;i<=cut;i++){
            W v=(rk ^ ((0-((t>>i)&1)) & rp))>>(64-i);
            while(v){
                int j=63-__builtin_clzll(v);
                if(!basis[j]){basis[j]=v;break;}
                v^=basis[j];
            }
        }
        for(int j=0;j<cut;j++)if(!basis[j]){
            W v=W(1)<<j;
            for(int i=j+1;i<cut;i++)v|=W(__builtin_parityll(basis[i]&v))<<i;
            nulls[size++]=v;
        }
        st.labels+=W(1)<<tail;st.dimension[size]++;
        Picture cols[41];
        for(int i=0;i<=tail;i++){
            cols[i]=image[i];
            U v=window(times(z.k,fixed[i]))^(window(z.t)&partial[i]);
            cols[i].value^=splat(v);
        }
        for(int i=0;i<size;i++){
            B h=mirror_change(nulls[i],81);
            cols[tail+1+i]=column(z,h,window(times(p,h)));
        }
#define DISPATCH(I) case I: test<tail+1+I>(lo,cols,st);break
        switch(size){
            DISPATCH(0);DISPATCH(1);DISPATCH(2);DISPATCH(3);DISPATCH(4);
            DISPATCH(5);DISPATCH(6);DISPATCH(7);DISPATCH(8);
            default: large(lo,cols,tail+size+1,st);break;
        }
#undef DISPATCH
    }
};
}
int main(int argc,char**argv){
    if(argc!=6){std::cerr<<"a swap first stop threads\n";return 1;}
    int a=std::stoi(argv[1]),sw=std::stoi(argv[2]),threads=std::stoi(argv[5]);
    W lo=std::stoull(argv[3]),hi=std::stoull(argv[4]);
    assert((a==3||a==4)&&(sw==0||sw==1)&&threads>0&&lo<hi&&hi<=(W(1)<<cut));
    Census job(a,sw);
    std::atomic<W> start(lo);
    Statistics total;
    std::vector<std::thread> workers;
    for(int i=0;i<threads;i++)workers.emplace_back([&](){
        Statistics s{};
        while(true){
            const W step=8192,pos=start.fetch_add(step);
            if(pos>=hi)break;
            for(W ix=pos;ix<std::min(pos+step,hi);ix++)job.scan(ix,s);
        }
        std::lock_guard<std::mutex> hold(guard);
        total.add(s);
    });
    for(auto &worker:workers)worker.join();
    assert(total.labels==((hi-lo)<<tail));
    std::cerr<<a<<' '<<sw<<' '<<cut<<' '<<lo<<' '<<hi<<' '<<total.labels<<' '
             <<total.projected<<' '<<total.live<<' '<<total.skipped<<' '<<total.emitted;
    for(auto n:total.dimension)std::cerr<<' '<<n;
    std::cerr<<'\n';
}
