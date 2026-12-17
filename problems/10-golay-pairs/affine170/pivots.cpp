// A second traversal. Solve on columns in the space of equations,
// retaining coordinates of linear combinations in the pivot bits.
// The coefficient matrix is tabulated by polarization, including
// the contribution from the root one. Field arithmetic is binary.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif
using namespace std;
using Row=uint64_t;
using Block=__uint128_t;
static constexpr Block mask=(Block(1)<<85)-1;
static constexpr Row keep=(Row(1)<<42)-1;
struct Entry {
    Block x,y;
    Entry operator^(Entry b) const {return {x^b.x,y^b.y};}
};
inline Block mul64(Row a,Row b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return Block(vmull_p64(a,b));
#else
    Block v=0;
    while(b) { v^=Block(a)<<__builtin_ctzll(b);b&=b-1; }
    return v;
#endif
}
// Width 85. Return the two halves of an ordinary product.
inline Entry times85(Block a,Block b) {
    Block x=mul64(a,b);
    Block y=mul64(a>>64,b)^mul64(a,b>>64);
    Block z=mul64(a>>64,b>>64);
    return {(x^(y<<64))&mask,(x>>85)^(y>>21)^(z<<43)};
}
inline Block cyc(Block a, Block b){
    Entry t=times85(a,b);
    return t.x^t.y;
}
inline Block rotate(Block a,int j){
    return ((a<<j)&mask)^(a>>(85-j));
}
// Return the actual low and high halves. Anchor the free symmetric
// parameter by its value at one. Both nonsymmetric summands use
// opposite halves of the length-85 interval.
constexpr Block section(){
    Block f=0;
    for(int j=0;j<85;j++)if((j>42?j-85:j)%2)f|=Block(1)<<j;
    return f;
}
constexpr Block leftHalf=(Block(1)<<43)-2,rightHalf=mask^leftHalf^1;
constexpr Block positions=section();
inline Entry halves(Block d,Block u){
    Block high=rotate((d&positions)^cyc(d,u),42);
    return {rotate(d,42)^high,high};
}
inline Block cum(Block x){
    for(int j=1;j<85;j*=2)x^=x<<j;
    return x&mask;
}
// Compute the four blocks of ST + J(S cap T) + z^169.
inline array<Block,4> defect(Entry s,Entry t){
    Entry a=times85(s.x,t.x), b=times85(s.y,t.y);
    Entry r=times85(s.x,t.y)^times85(s.y,t.x);
    Block x=cum(s.x&t.x),y=cum(s.y&t.y);
    y^=(0-(x>>84))&mask;
    Block h=(0-(y>>84))&mask;
    return {a.x^x,a.y^r.x^y^(Block(1)<<84),b.x^r.y^h^x,b.y^h^y};
}
struct alignas(16) Matrix {
    // The last slot is the right hand side. Keep one padding column
    // before it to make the first 42 real columns easy to vectorize.
    Row data[44]{};
    Matrix& operator^=(const Matrix& m){
        for(int i=0;i<44;i++)data[i]^=m.data[i];
        return *this;
    }
};
static Matrix build(Entry digit) {
    auto project=[&](Block w){
        auto f=defect(halves(digit.x,w^leftHalf),halves(digit.y,w^rightHalf));
        // Read the upper half (bits 42..83) of the palindrome.
        return Row((f[2]^f[3])>>42)&keep;
    };
    Matrix m;
    m.data[43]=project(0);
    for(int i=0;i<42;i++){
        int j=42-i;
        m.data[i]=m.data[43]^project((Block(1)<<j)|(Block(1)<<(85-j)));
    }
    return m;
}
struct Digit {
    Entry z;
    Matrix linear;
    vector<vector<Matrix>> interaction;
};
using Axis=vector<Digit>;
struct Grid {
    vector<Axis> g;
    Matrix base=build({mask,mask});
    Row size=1;
    Grid(const char *file,int u) {
        ifstream in(file);
        in>>hex;
        vector<int> lengths;
        if(u==16)lengths={31,31,31,31,15,15,3};
        else if(u==13||u==38)lengths={509,509,7,7,3};
        else throw runtime_error("multiplier");
        for(int n:lengths) {
            size*=n;
            g.emplace_back(n);
            for(auto& d:g.back()) {
                Row a,b,c,e;
                if(!(in>>a>>b>>c>>e) || (a>>21) || (c>>21)) throw runtime_error("table");
                d.z={Block(a)<<64|b,Block(c)<<64|e};
                d.linear=build(d.z^Entry{mask,mask});
                d.linear^=base;
                d.interaction.resize(g.size()-1);
                for(int j=0;j<int(g.size())-1;j++) {
                    for(const Digit& p:g[j]){
                        Matrix t=build(d.z^p.z);
                        t^=build(d.z);
                        t^=build(p.z);
                        d.interaction[j].push_back(t);
                    }
                }
            }
        }
        in>>ws;
        if(!in.eof())throw runtime_error("trailing input");
    }
};
#if defined(__aarch64__) && !defined(PORTABLE)
using Two=uint64x2_t;
template<int i> inline __attribute__((always_inline))
void sweep(Two* c,Two& used,Row* keys,Row* freeCols) {
    if constexpr(i<21) {
        Two a=vdupq_laneq_u64(c[i],0),first=vbicq_u64(a,used);
        Two p=first&(-first);
        Two b=vdupq_laneq_u64(c[i],1);
        // The pivot bit originally set is kept as a label.
        b^=(a^p)&vtstq_u64(b,p);
        used|=p;
        Two second=vbicq_u64(b,used);
        Two q=second&(-second);
        used|=q;
        vst1q_u64(keys+2*i,vzip1q_u64(p,q));
        vst1q_u64(freeCols+2*i,vzip1q_u64(a,b));
#pragma clang loop unroll(full)
        for(int j=i+1;j<22;j++) {
            Two v=c[j];
            v^=(a^p)&vtstq_u64(v,p);
            c[j]=v^((b^q)&vtstq_u64(v,q));
        }
        sweep<i+1>(c,used,keys,freeCols);
    }
}
#endif
struct Counts {
    Row frequencies[2][43]{},lifts=0,hits=0,calls=0;
    bool check=false;
    inline void verify(Entry z, Row label, Row u) {
        Block w=0;
        Row original=u;
        while(u) {
            int j=42-__builtin_ctzll(u);
            w^=(Block(1)<<j)|(Block(1)<<(85-j));u&=u-1;
        }
        auto f=defect(halves(z.x,w^leftHalf),halves(z.y,w^rightHalf));
        if(check && ((f[2]^f[3])&keep))throw runtime_error("invalid solution");
        if(!(f[0]|f[1]|f[2]|f[3])) {
            ++hits;
            cout<<"hit "<<label<<' '<<original<<'\n';
        }
    }
    __attribute__((noinline)) void solve(const Matrix& a,const Matrix& b,const Matrix& t,Entry z,Row label){
        Row key[42],residual[42],used=0,tar=0;
        ++calls;
#if defined(__aarch64__) && !defined(PORTABLE)
        Two v[22];
#pragma clang loop unroll(full)
        for(int i=0;i<22;i++)
            v[i]=vld1q_u64(a.data+2*i)^vld1q_u64(b.data+2*i)^vld1q_u64(t.data+2*i);
        Two done={0,0};
        sweep<0>(v,done,key,residual);
        used=done[0];tar=v[21][1];
#else
        Matrix v=a;
        v^=b;v^=t;
        for(int i=0;i<42;i++){
            Row x=v.data[i],newbits=x&~used;
            key[i]=newbits&-newbits;residual[i]=x;used|=key[i];
            for(int j=i+1;j<44;j++)if(v.data[j]&key[i])v.data[j]^=x^key[i];
        }
        tar=v.data[43];
#endif
        if(check){
            Matrix r=build(z);
            for(int j=0;j<44;j++) if((a.data[j]^b.data[j]^t.data[j])!=r.data[j])
                throw runtime_error("polarization");
        }
        int dim=42-__builtin_popcountll(used);
        bool bad=bool(tar&~used);
        ++frequencies[bad][dim];
        if(bad)return;
        Row sol=0,gen[42]{};
#pragma clang loop unroll(full)
        for(int i=0;i<42;i++)sol|=Row(bool(key[i]&tar))<<i;
        if(dim) {
            int k=0;
            for(int i=0;i<42;i++)if(!key[i]){
                Row v=Row(1)<<i;
                for(int j=0;j<i;j++)v|=Row(bool(key[j]&residual[i]))<<j;
                gen[k++]=v;
            }
            if(k!=dim)throw runtime_error("rank");
        }
        Row count=Row(1)<<dim;
        if(~Row(0)-lifts<count)throw runtime_error("overflow");
        lifts+=count;
        for(Row v=0;v<count;v++) {
            if(v)sol^=gen[__builtin_ctzll(v)];
            verify(z,label,sol);
        }
    }
};

int main(int argc,char** argv) {
    if(argc<5||argc>6)return 2;
    const clock_t tick=clock();
    Grid grid(argv[1],stoi(argv[2]));
    auto& g=grid.g;
    Counts c;
    c.check=argc>5;
    if(c.check && string(argv[5])!="check")return 2;
    Row begin=stoull(argv[3]),end=stoull(argv[4]),K=g[0].size(),L=g[1].size();
    if(begin>=end || end>grid.size)return 2;
    Row unit=K*L;
    vector<Matrix> data(K+L);
    vector<size_t> vals(g.size());
    for(Row group=begin/unit; group<=(end-1)/unit; ++group){
        Entry z{mask,mask};
        Matrix center=grid.base;
        Row label=group*unit,v=group;
        for(size_t i=2;i<g.size();i++){
            vals[i]=v%g[i].size();
            v/=g[i].size();
            auto& digit=g[i][vals[i]];
            z=z^digit.z;
            center^=digit.linear;
            for(size_t j=2;j<i;j++)center^=digit.interaction[j][vals[j]];
        }
        for(int side=0;side<2;side++)for(size_t k=0;k<g[side].size();k++){
            Matrix& t=data[side*K+k];
            t=g[side][k].linear;
            if(side==1)t^=center;
            for(size_t i=2;i<g.size();i++)t^=g[i][vals[i]].interaction[side][k];
        }
        for(size_t j=0;j<L;j++){
            const Digit& p=g[1][j];
            Row line=label+j*K;
            Entry w=z^p.z;
            if(line>=end || line+K<=begin)continue;
            for(size_t k=max(line,begin)-line;k<min(line+K,end)-line;k++){
                c.solve(data[k],data[K+j],p.interaction[0][k],w^g[0][k].z,line+k);
            }
        }
        if(group%1024==0)cerr<<"through "<<min(label+unit,end)<<" cpu "
                                  <<double(clock()-tick)/CLOCKS_PER_SEC<<'\n';
    }
    if(c.calls!=end-begin)throw runtime_error("range");
    cout<<"total "<<begin<<' '<<end<<' '<<c.calls<<' '<<c.lifts<<' '<<c.hits<<'\n';
    for(int i=0;i<2;i++) {
        cout<<(i?"inconsistent":"consistent");
        for(Row v:c.frequencies[i])cout<<' '<<v;
        cout<<'\n';
    }
    cout.flush();
    cerr<<"elapsed cpu "<<double(clock()-tick)/CLOCKS_PER_SEC<<'\n';
    return cout && c.hits==0?0:1;
}
