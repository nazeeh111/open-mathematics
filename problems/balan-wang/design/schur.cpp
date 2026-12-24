// Rigorous lower tests by one-sided Schur complements.
//
// The input matrix is a symmetric integer lower approximation. At every
// stage floor the entries of the Schur complement and subtract its size
// on the diagonal. Rounding then decreases the matrix in Loewner order.
// Any inconclusive subtree is sent back to the exact integer checker.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using W = std::int64_t;
using Z = __int128;
using U = std::uint64_t;
constexpr W limit=W(1)<<60;
constexpr int cap=40;
using Matrix=std::array<std::array<W,cap>,cap>;
U choose(int n,int k){
    if(k<0 || k>n)throw std::logic_error("invalid suffix size");
    U x=1;
    for(int i=1;i<=k;++i)x=x*U(n+1-i)/U(i);
    return x;
}
struct Scan {
    int n,m;
    U passed=0,unknown=0;
    std::vector<Matrix> a;
    explicit Scan(int n_,int m_):n(n_),m(m_),a(m_+1){}
    void unresolved(U mask,int first,int need) {
        unknown+=choose(n-first,need);
        if(unknown>10000)throw std::runtime_error("rounding inconclusive on too many blocks");
        std::cout<<"check "<<mask<<'\n';
    }
    // a[depth] stores the remaining lower triangle at original indices.
    bool reduce(int depth,int i){
        const auto& h=a[depth];
        auto& next=a[depth+1];
        const W pivot=h[i][i];
        if(pivot<=0)return false;
        for(int j=i+1;j<n;++j)for(int k=i+1;k<=j;++k){
            const Z x=Z(h[j][i])*h[k][i];
            // ceil(x / pivot), including for negative x
            const Z correction=x/pivot+(x%pivot>0 ? 1 : 0);
            Z z=Z(h[j][k])-correction;
            if(j==k)z-=n-i-1;
            if(z < -Z(limit) || z>Z(limit))return false;
            next[j][k]=W(z);
        }
        return true;
    }
    void walk(int depth,int first,U mask){
        int need=m-depth;
        const auto& h=a[depth];
        if(need==2){
            for(int i=first;i<n-1;++i)for(int j=i+1;j<n;++j){
                if(h[i][i]>0 && Z(h[i][i])*h[j][j]>Z(h[j][i])*h[j][i])
                    ++passed;
                else unresolved(mask|(U(1)<<i)|(U(1)<<j),j+1,0);
            }
            return;
        }
        for(int i=first;i<=n-need;++i){
            U next=mask|(U(1)<<i);
            if(reduce(depth,i))walk(depth+1,i+1,next);
            else unresolved(next,i+1,need-1);
        }
    }
    void run(){
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
            W x;
            if(!(std::cin>>x) || x < -limit || x>limit)
                throw std::invalid_argument("integer range");
            a[0][i][j]=x;
        }
        walk(0,0,0);
        if(passed+unknown!=choose(n,m))throw std::logic_error("incomplete scan");
        std::cout<<"done "<<passed<<" "<<unknown<<'\n';
    }
};
}
int main(){
    try {
        int n,m;
        if(!(std::cin>>n>>m) || m<2 || n>cap || m>n)
            throw std::invalid_argument("expected 2 <= m <= n <= 40");
        Scan(n,m).run();
        std::cin>>std::ws;
        if(!std::cin.eof())throw std::invalid_argument("trailing data");
    }catch(const std::exception& e){
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
