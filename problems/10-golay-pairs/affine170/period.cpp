// Period obstruction for C, from ordinary binary selector equations.
// c++ -O3 -std=c++17 -Wall -Wextra period.cpp -o period
// ./period 25
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using U=std::uint64_t;
constexpr int maxq=25;
constexpr int words=5; // 320 bits
struct Bits {
    U x[words]{};
    void flip(int j) {
        if(j<0||j>=64*words)throw std::logic_error("variable out of range");
        x[j/64]^=U(1)<<(j%64);
    }
    Bits& operator^=(const Bits& other){
        for(int k=0;k<words;++k)x[k]^=other.x[k];
        return *this;
    }
    friend Bits operator^(Bits a,const Bits& b){return a^=b;}
};
// Low (q-1)/2 bits of D+E for palindromes of width q, middle
// bits one, DE = z^(q-1) modulo 1+z^q. Enumeration uses no factor tables.
using Flags=std::vector<unsigned char>;
Flags admissible(int q){
    unsigned half=1u<<(q/2), mask=(1u<<q)-1;
    Flags valid(half);
    std::vector<unsigned> pal;
    for(unsigned x=0;x<half;x++){
        unsigned w=x|half;
        for(int i=0;i<q/2;i++) if((x>>i)&1) w|=1u<<(q-1-i);
        pal.push_back(w);
    }
    for(auto x:pal)for(auto y:pal){
        unsigned xy=0;
        for(unsigned z=x;z;z&=z-1){
            int i=__builtin_ctz(z);
            xy^=((y<<i)&mask)^(y>>(q-i));
        }
        if(xy==(1u<<(q-1)))valid[(x^y)&(half-1)]=1;
    }
    valid[0]=0; // C=0 gives the singleton obstruction.
    return valid;
}
struct Test {
    int q,h,m,n,c,L;
    std::map<int,int> variables;
    std::array<std::vector<Bits>,maxq> rows; // constant, then change for each a_i
    Bits unit;
    const Flags& valid;
    int label(int index){
        auto j=variables.emplace(index,int(variables.size())+1);
        return j.first->second;
    }
    // S_i is affine in initial bits and an arbitrary symmetric q-periodic
    // deviation d, with d_{(q-1)/2}=0.
    void folded(Bits& w,int index){
        int j=index%q;
        if(j!=q/2)w.flip(label(-1-std::min(j,q-1-j)));
        if(index==c)w^=unit;
    }
    Bits s(int i){
        Bits w;
        if(i<0 || i>=n)return w;
        if(i>=m){i-=m;folded(w,i);}
        if(i>c){i=m-1-i;w^=unit;folded(w,i);}
        w.flip(i?label(i):0);
        return w;
    }
    // Coefficient i in (1+z^(2q)) times the ordinary defect, i<n.
    void add(int i){
        if(i<0||i>=n)throw std::logic_error("bad index");
        Bits b[maxq]{};
        for(int k:{i,i-L}){
            if(k%2==0) b[0]^=s(k/2);
            if(k==n-1)b[0]^=unit;
            b[0]^=s(k-c)^s(k-c-m);
        }
        for(int j=0;j<L && j<=i;++j){
            int r=i-j,t=r%L;
            Bits w=s(r);
            if(r!=c && r!=c+m)b[0]^=w;
            // B*S and J_(2q)*((1+A) intersection S).
            int u=std::min(j,L-1-j),v=std::min(t,L-1-t);
            if(u)b[u]^=w;
            if(v)b[v]^=w;
        }
        for(int k=0;k<q;k++)rows[k].push_back(b[k]);
    }
    Test(int a,int b,const Flags& ok):q(a),h(b),m(a*b),n(2*m),c(m/2),L(2*a),valid(ok) {
        unit.flip(0);
        if(h<13) {
            for(int i=0;i<n;++i)add(i);
        } else {
            for(int i=0;i<=4*q;++i)add(i);
            for(int i=c-4*q;i<=c+4*q;++i)if(i&1)add(i);
            for(int i=m-4*q;i<=m+4*q;++i)add(i);
        }
    }
    // Eliminate nonconstant variables. Return one-based index of the
    // first contradictory equation, or zero if the system is consistent.
    template<int w> int contradiction() const {
        std::array<Bits,64*w> piv;
        U used[w]{};
        int i=0;
        for(Bits row:rows[0]){
            ++i;
            for(int k=w-1;k>=0;--k){
                while(row.x[k]){
                    int t=63-__builtin_clzll(row.x[k]);
                    int j=64*k+t;
                    if(!j)return i;
                    U bit=U(1)<<t;
                    if(!(used[k]&bit)){
                        used[k]|=bit;
                        piv[j]=row;
                        goto inserted;
                    }
                    for(int z=0;z<=k;++z)row.x[z]^=piv[j].x[z];
                }
            }
          inserted:;
        }
        return 0;
    }
    template<int w> void run(){
        if(variables.size()>=64*w)throw std::logic_error("insufficient width");
        unsigned count=(1u<<(q-1))-1,unresolved=0;
        U sum=0;
        unsigned tested=0,diff=0;
        int last=0;
        for(unsigned j=1;j<=count;++j){
            auto& delta=rows[1+__builtin_ctz(j)];
            for(size_t i=0;i<delta.size();++i) rows[0][i]^=delta[i];
            // Toggling the bit i of the first half of the palindrome
            // toggles the pair i,q-1-i in its fold, except at the centre.
            int i=1+__builtin_ctz(j);
            if(i!=q/2)diff^=1u<<std::min(i,q-1-i);
            if(!valid[diff])continue;
            ++tested;
            int at=contradiction<w>();
            last=std::max(at,last);sum+=at;
            if(!at){
                std::cout<<"survivor "<<q<<' '<<h<<' '<<(j^(j>>1))<<'\n';
                ++unresolved;
            }
        }
        std::cout<<"period "<<q<<' '<<h<<' '<<count<<' '<<tested<<' '<<variables.size()<<' '
                 <<rows[0].size()<<' '<<sum<<' '<<last<<' '<<unresolved<<std::endl;
    }
    void execute(){
        if(variables.size()<64)run<1>();
        else if(variables.size()<128)run<2>();
        else if(variables.size()<192)run<3>();
        else if(variables.size()<256)run<4>();
        else run<5>();
    }
};
}
int main(int argc,char**argv){
    if(argc<2||argc>3)throw std::invalid_argument("period last [first]");
    int last=std::stoi(argv[1]),first=argc==3?std::stoi(argv[2]):3;
    if(first<3||last>maxq||first>last||!(first&1)||!(last&1))return 2;
    for(int q=first;q<=last;q+=2){
        Flags valid=admissible(q);
        for(int h:{3,5,7,9,11,61,63})Test(q,h,valid).execute();
    }
    return std::cout?0:2;
}
