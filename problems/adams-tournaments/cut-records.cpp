// Independent finite controls for the two counting inequalities on a cut.
// c++ -O3 -std=c++17 -Wall -Wextra cut-records.cpp -o cut-records.local
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

#ifdef NDEBUG
#error The certificate uses assertions.
#endif

namespace {
using Word = std::array<unsigned,6>;
using Count = std::int64_t;

Count cycles(const Word& g, int first, int last, unsigned seen) {
    Count z=0;
    if (__builtin_popcount(seen)>=3 && ((g[last]>>first)&1)) ++z;
    unsigned mask=g[last]&~seen&(~0u<<first);
    while(mask) {
        int v=__builtin_ctz(mask);
        z+=cycles(g,first,v,seen|(1u<<v));
        mask&=mask-1;
    }
    return z;
}

Count cycles(const Word& g,int n) {
    Count z=0;
    for (int i=0;i<n;++i) z+=cycles(g,i,i,1u<<i);
    return z;
}

struct CountCut {
    Word g;
    int a,n;
    Count N[5]{}, margin=0;
    // Read all cyclic words up to rotation, allowing the joins A to B
    // in either direction. Unlike the cycle routine, this permits digons.
    void visit(int first,int last,unsigned seen,int k,int bad) {
        // Closing at the least A label may use an internal A step.
        if (k && (g[last]>>first&1)) {
            ++N[k];
            margin+=(bad==0 ? k : -(bad==1));
        }
        for(int v=first+1;v<n;++v) if (!(seen>>v&1)) {
            bool join=last<a && v>=a;
            bool wrong=!(g[last]>>v&1);
            if (!join && wrong) continue;
            visit(first,v,seen|(1u<<v),k+join,bad+wrong);
        }
    }

    Count run(int q,int d) {
        for (int i=0;i<a;++i) visit(i,i,1u<<i,0,0);
        Count before=cycles(g,n), diff=0;
        for (int i=a;i<n;++i) for (int j=0;j<a;++j) if (g[i]>>j&1) {
            Word h=g;
            h[i]^=1u<<j;
            h[j]^=1u<<i;
            diff+=cycles(h,n)-before;
        }
        assert(margin==-diff-q && N[1]>=q);
        if (d==1 && q>=2) assert(diff<0);
        Count total=0,fact=1;
        for (int k=1;k<=3;++k) {
            assert(N[k]%fact==0);
            total+=N[k]/fact;
            fact*=k;
            assert(N[k+1]*(k+1)*(k+1)*(k+1)>=k*(q-(2*d-1)*k)*N[k]);
        }
        return total;
    }
};

void small() {
    Count count=0,match=0,total=0;
    for (int n=4;n<=6;++n) for(int bit=0;bit<(1<<(n*(n-1)/2));++bit) {
        Word g{};
        int x=bit;
        for(int i=0;i<n;++i) for(int j=0;j<i;++j) {
            if (x&1) g[i]|=1u<<j; else g[j]|=1u<<i;
            x>>=1;
        }
        for(int a=1;a<n;++a) {
            int q=0;
            Word degree{};
            for(int i=a;i<n;++i) for(int j=0;j<a;++j) if (g[i]>>j&1) {
                ++q; ++degree[i]; ++degree[j];
            }
            if (!q) continue;
            int d=*std::max_element(degree.begin(),degree.end());
            ++count;
            if (d==1 && q>=2) ++match;
            total+=CountCut{g,a,n}.run(q,d);
        }
    }
    std::cout<<"orders 4-6 positive cuts "<<count<<" records "<<total
             <<" matchings with at least two edges "<<match<<"\n";
}

// Count cyclic orders by number of forbidden joins, fixing label 0 first.
// Test nontrivial sizes of the switching inequality including equality
// of k and 5d+3. Row and column degrees have the same bound d.
void joins(int k,int d,int offset) {
    auto bad=[=](int i,int j){return (j-i-offset+2*k)%k<d;};
    using Coeff=std::array<Count,15>;
    assert(k<=14 && k>4*d+3);
    std::vector<Coeff> dp((1<<k)*k);
    dp[k][0]=1;
    for (int mask=1;mask<(1<<k);mask+=2)
        for(int i=0;i<k;++i) if (mask>>i&1)
            for(int j=1;j<k;++j) if (!(mask>>j&1)) {
                auto& out=dp[(mask|(1<<j))*k+j];
                auto& in=dp[mask*k+i];
                for(int h=0;h<__builtin_popcount(mask);++h)
                    out[h+bad(i,j)]+=in[h];
            }
    Coeff p{};
    for(int i=1;i<k;++i) for(int j=0;j<k;++j)
        p[j+bad(i,0)]+=dp[((1<<k)-1)*k+i][j];
    Count fact=1;
    for(int i=1;i<k;++i) fact*=i;
    assert(std::accumulate(p.begin(),p.end(),Count(0))==fact);
    for(int j=1;j<=k;++j) {
        Count prev=0;
        for(int u=1;u<=std::min(4,j);++u) prev+=p[j-u];
        assert(j*p[j]*(k-4*d-3)<=k*d*prev);
    }
    if (k>=5*d+3) assert(p[1]<=k*p[0]);
    std::cout<<"k "<<k<<" d "<<d<<" offset "<<offset
             <<" good "<<p[0]<<" one bad "<<p[1]<<" total "<<fact<<"\n";
}
}

int main() {
    small();
    for (int k:{8,9,12,13,14})
        for(int offset:{1,2,k-1}) joins(k,k<12?1:2,offset);
}
