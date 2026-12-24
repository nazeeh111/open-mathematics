// Fast searches for singular values below a trial level. Floating point only.
// A separate integer program (schur.cpp) verifies lower bounds.
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <array>
#include <vector>
using Mask = std::uint64_t;
namespace {
constexpr int cap = 40;
using Mat = std::array<std::array<double,cap>,cap>;
struct Search {
    int n,m,limit;
    Mask* out;
    std::vector<Mat> a;
    int size=0;
    Search(int n_,int m_,int k_,Mask* ptr) : n(n_),m(m_),limit(k_),out(ptr),a(m+1) {}
    void extend(int k,int first,Mask mask) {
        if(size>=limit)return;
        if(!k)out[size++]=mask;
        else for(int i=first;i<=n-k && size<limit;++i)
            extend(k-1,i+1,mask|(Mask(1)<<i));
    }
    void walk(int d,int first,Mask mask) {
        const auto& h=a[d];
        int k=m-d;
        if(k==2){
            for(int i=first;i<n-1;++i)for(int j=i+1;j<n;++j){
                if(h[i][i]>0.0 && h[i][i]*h[j][j] > h[j][i]*h[j][i])continue;
                out[size++]=mask|(Mask(1)<<i)|(Mask(1)<<j);
                if(size>=limit)return;
            }
            return;
        }
        auto& child=a[d+1];
        for(int i=first;i<=n-k && size<limit;++i) {
            const Mask next=mask|(Mask(1)<<i);
            if(!(h[i][i]>1e-275)){
                extend(k-1,i+1,next);
                continue;
            }
            double inverse=1.0/h[i][i];
            for(int j=i+1;j<n;++j){
                const double v=inverse*h[j][i];
                for(int l=i+1;l<=j;++l)
                    child[j][l]=h[j][l]-v*h[l][i];
            }
            walk(d+1,i+1,next);
        }
    }
};
}

extern "C" int threshold(int n,int m,const double* gram,double z,
                         Mask* out,int limit) {
    if(n<m || m<2 || n>cap || !(z>=0.) || !std::isfinite(z) || limit<1 || !gram || !out)
        return -1;
    try{
        Search s(n,m,limit,out);
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j)
            s.a[0][i][j]=gram[i*n+j]-(i==j ? z*z : 0.);
        s.walk(0,0,0);
        return s.size;
    }catch(...){return -1;}
}
