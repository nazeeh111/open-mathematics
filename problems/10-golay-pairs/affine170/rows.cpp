// Polynomial and affine operations at length 170.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <chrono>
#include <iostream>
#include <fstream>
#include <string>
#include <stdexcept>
#include <vector>
#include <ctime>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif
using U=uint64_t;
using W=__uint128_t;
constexpr W bit(int n){return W(1)<<n;}
constexpr W H=bit(85)-1;
constexpr U mask=U(bit(42)-1);
#if defined(PAIRED)
constexpr int width=509;
constexpr U total=38084907;
constexpr int rad[]={509,509,7,7,3};
constexpr int digits_n=5;
constexpr U interval=509*509*4;
#else
constexpr int width=31;
constexpr U total=623376675;
constexpr int rad[]={31,31,31,31,15,15,3};
constexpr int digits_n=7;
constexpr U interval=31*31*31*31;
#endif
struct Pair{
    W a,b;
    Pair operator^(Pair o)const{return {a^o.a,b^o.b};}
};
inline W mul(U a,U b){
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return W(vmull_p64(a,b));
#else
    W r=0;for(;a;a&=a-1)r^=W(b)<<__builtin_ctzll(a);return r;
#endif
}
inline W cyc(W a,W b){
    W p=mul(a,b),r=mul(a>>64,b>>64),s=mul(a^(a>>64),b^(b>>64))^p^r;
    W low=p^(s<<64);
    return (low&H)^(low>>85)^((r^(s>>64))<<43);
}
inline W rot(W a){return ((a<<42)&H)^(a>>43);}
inline U rev(U a){
#if defined(__clang__)
    return __builtin_bitreverse64(a);
#else
    U r=0;for(int i=0;i<64;i++){r=(r<<1)|(a&1);a>>=1;}return r;
#endif
}
inline W sym(U a){return (W(a)<<1) | (W(rev(a))<<21);}
constexpr W odd_mask(){
    W x=0;for(int i=1;i<43;i+=2)x|=bit(i)|bit(85-i);return x;
}
constexpr W odd=odd_mask(),L=bit(43)-2,R=H^(bit(43)-1);
inline W high(W d,W v){return rot((d&odd)^cyc(d,v));}
inline U prefix(U v){
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return U(mul(v,~U(0)));
#else
    for(int i=1;i<64;i*=2)v^=v<<i;return v;
#endif
}
inline U rhs(Pair s,Pair t){
    // Blocks two and three of the defect, added on their low 42 sites.
    // hi = s.b*t.b folded at 85, cross-high from mixed terms.
    W lo=cyc(s.b,t.b);
    auto upper=[](W a,W b){
        W p=mul(a,b),r=mul(a>>64,b>>64),s=mul(a^(a>>64),b^(b>>64))^p^r;
        return ((p^(s<<64))>>85)^((r^(s>>64))<<43);
    };
    W cross=upper(s.a,t.b)^upper(s.b,t.a);
    W base=s.a&t.a;
    U fill=U(0)-__builtin_parityll(U(base)^U(base>>64));
    return (U(lo^cross)^prefix(U(base^(s.b&t.b)))^fill)&mask;
}
struct alignas(16) Mat{
    U r[42];
    Mat operator^(const Mat& b)const{
        Mat c;
        for(int i=0;i<42;i++)c.r[i]=r[i]^b.r[i];
        return c;
    }
};
Mat form(W d,W e){
    W a=rot(d),b=rot(e);
    Mat t{};
    U c=0;
    for(int i=-1;i<42;i++){
        W v=i<0?0:sym(U(1)<<i);
        W h=high(d,v^L),k=high(e,v^R);
        U z=rhs({a^h,h},{b^k,k})^c;
        if(i<0)c=z;
        for(int j=0;j<42;j++)t.r[j]|=((z>>j)&1)<<(i<0?42:i);
    }
    return t;
}
struct Entry {Pair p;Mat m;};
Pair digits[digits_n][width];
std::vector<Mat> mixed;
void prepare(const char *file){
    std::ifstream f(file);f>>std::hex;
    for(int j=0;j<digits_n;j++)for(int k=0;k<rad[j];k++){
        U a,b,c,d;
        if(!(f>>a>>b>>c>>d) || (a>>21) || (c>>21))throw std::runtime_error("bad table");
        digits[j][k]={(W(a)<<64)|b,(W(c)<<64)|d};
    }
    f>>std::ws;
    if(!f.eof())throw std::runtime_error("extra table data");
    // Precompute the cross term in the lowest two digits.
    mixed.resize(width*width);
    for(int i=0;i<width;i++)for(int j=0;j<width;j++){
        Pair x=digits[0][i],y=digits[1][j];
        mixed[j*width+i]=form(x.a,y.b)^form(y.a,x.b);
    }
}
void hexp(W x){if(x>=16)hexp(x>>4);std::cout<<"0123456789abcdef"[x&15];}
void hit(U idx,Pair z,U u){
    W a=high(z.a,sym(u)^L),b=high(z.b,sym(u)^R);
    Pair s={rot(z.a)^a,a},t={rot(z.b)^b,b};
    if(!(s.a&1))s=s^Pair{H,H};
    if(!(t.a&1))t=t^Pair{H,H};
    std::cout<<"hit "<<idx<<' ';hexp(s.a);std::cout<<' ';hexp(s.b);
    std::cout<<' ';hexp(t.a);std::cout<<' ';hexp(t.b);std::cout<<'\n';
}
struct Census{
    U histogram[2][43]{},calls=0,lifts=0,found=0;
    bool trace=false;
    inline __attribute__((always_inline)) void finish(const U *rows,U piv,U idx,Pair z){
        U free=mask&~piv;
        int dim=__builtin_popcountll(free);
        bool bad=bool(piv>>42);
        histogram[bad][dim]++;
        if(trace)std::cout<<"lift "<<idx<<' '<<int(bad)<<' '<<dim<<'\n';
        if(bad)return;
        if (~U(0)-lifts < (U(1)<<dim)) throw std::overflow_error("lift counter");
        lifts+=U(1)<<dim;
        U f=0;
        do{
            U u=f|(U(1)<<42);
#pragma clang loop unroll(full)
            for(int i=41;i>=0;--i) {
                U r=rows[i];
                U add=0-__builtin_parityll(u&r);
                u^=add & (r&-r);
            }
            u&=mask;
            // The lowest 42 coefficients come only from the initial halves.
            W w=sym(u);
            U s=U(rot(z.a)^high(z.a,w^L)),t=U(rot(z.b)^high(z.b,w^R));
            if(!((U(mul(s,t))^prefix(s&t))&mask)){
                hit(idx,z,u);found++;
            }
            f=(f-free)&free;
        }while(f);
    }

#if defined(__aarch64__) && !defined(SCALAR)
    using Vec=uint64x2_t;
    template<int i> __attribute__((always_inline)) static inline
    void eliminate(Vec *a, Vec& seen, U *rows){
        if constexpr(i<21){
            Vec curr=a[i];
            Vec even=vdupq_laneq_u64(curr,0);
            Vec pe=even&(-even);
            Vec both=curr^(even&vtstq_u64(curr,pe));
            Vec oddrow=vdupq_laneq_u64(both,1);
            Vec po=oddrow&(-oddrow);
            seen|=pe|po;
            vst1q_u64(rows+2*i,vzip1q_u64(even,oddrow));
#pragma clang loop unroll(full)
            for(int j=i+1;j<21;j++){
                Vec r=a[j];
                r^=even&vtstq_u64(r,pe);
                a[j]=r^(oddrow&vtstq_u64(r,po));
            }
            eliminate<i+1>(a,seen,rows);
        }
    }
#endif
    __attribute__((noinline)) void scan(const Mat& a,const Mat& b,const Mat& c,U idx,Pair z){
        calls++;
        U piv=0;
        alignas(16) U rows[42];
#if defined(__aarch64__) && !defined(SCALAR)
        Vec v[21];
#pragma clang loop unroll(full)
        for(int i=0;i<21;i++)
            v[i]=vld1q_u64(a.r+2*i)^vld1q_u64(b.r+2*i)^vld1q_u64(c.r+2*i);
        Vec seen={0,0};
        eliminate<0>(v,seen,rows);
        piv=seen[0];
#else
        for(int i=0;i<42;i++)rows[i]=a.r[i]^b.r[i]^c.r[i];
        for(int i=0;i<42;i++){
            U p=rows[i]&-rows[i];piv|=p;
            for(int j=i+1;j<42;j++)if(rows[j]&p)rows[j]^=rows[i];
        }
#endif
        finish(rows,piv,idx,z);
    }
    void run(U begin,U end){
        const U initial_calls=calls;
        constexpr U wide=width*width;
        for(U base=(begin/wide)*wide;base<end;base+=wide){
            U v=base/wide;
            Pair top{H,H};
            for(int k=2;k<digits_n;k++){
                top=top^digits[k][v%rad[k]];
                v/=rad[k];
            }
            Mat central=form(top.a,top.b);
            Mat column[width];
            for(int i=0;i<width;i++){
                Pair c=top^digits[0][i];
                column[i]=form(c.a,c.b);
            }
            for(int j=0;j<width;j++){
                U line=base+width*j;
                if(line+width<=begin || line>=end)continue;
                Pair d=top^digits[1][j];
                Mat row=central^form(d.a,d.b);
                U a=std::max(line,begin)-line,b=std::min(line+width,end)-line;
                for(U i=a;i<b;i++)
                    scan(column[i],row,mixed[j*width+i],line+i,d^digits[0][i]);
            }
        }
        if(calls-initial_calls!=end-begin)throw std::runtime_error("label count");
    }
};
int main(int argc,char **argv){
    if(argc<4||argc>5)throw std::runtime_error("table start stop [trace]");
    U begin=std::stoull(argv[2]),end=std::stoull(argv[3]);
    if(begin>=end||end>total)throw std::runtime_error("range");
    if(argc==5 && std::string(argv[4])!="trace")throw std::runtime_error("trace flag");
    prepare(argv[1]);Census c;c.trace=argc>4;
    constexpr U step=interval;
    for(U x=begin;x<end;x+=step){
        U y=std::min(x+step,end);
        c.run(x,y);
        std::cout<<"part "<<x<<" "<<y<<" "<<c.lifts<<" "<<c.found<<std::endl;
    }
    std::cout<<"total "<<begin<<' '<<end<<' '<<c.calls<<' '<<c.lifts<<' '<<c.found<<'\n';
    for(int j=0;j<2;j++){
        std::cout<<(j?"inconsistent":"consistent");
        for(int i=0;i<=42;i++)std::cout<<' '<<c.histogram[j][i];
        std::cout<<'\n';
    }
    std::cout.flush();
    return std::cout?0:2;
}
