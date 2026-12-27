// Search oracle only. All published inequalities are checked by integer programs.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <vector>
#include <utility>
#include <queue>
#include <cstdlib>

using Mask = std::uint64_t;
constexpr int maxm = 20;

// Complete each (m-1)-tuple with the unique last element making the sum zero.
// Among a set and its reflection, retain one. Bit zero denotes label zero.
struct Enumerator {
    int m, n, capacity;
    Mask *sets;
    int count = 0;
    void visit(int left, int start, int sum, Mask u, Mask neg) {
        if (left == 1) {
            int j = (n - sum%n)%n;
            if (j < start) return;
            u |= Mask(1)<<j;
            neg |= Mask(1)<<((n-j)%n);
            if (u<=neg) {
                if (count < capacity) sets[count] = u;
                ++count;
            }
            return;
        }
        for (int i=start;i<=n-left;i++) {
            visit(left-1,i+1,sum+i,u|(Mask(1)<<i),neg|(Mask(1)<<((n-i)%n)));
        }
    }
};
extern "C" int enumerate(int m, Mask *p, int size) {
    if (m<2 || m>16 || size<1) return -1;
    Enumerator e{m,2*m-1,size,p};
    e.visit(m,0,0,0,0);
    return e.count;
}

struct Block {
    int m;
    const double *g;
    int ix[maxm];
    bool above(double cutoff) const {
        double b[maxm][maxm];
        for (int i=0;i<m;i++) {
            double w=g[0]-cutoff;
            for (int j=0;j<i;j++) {
                double v=g[ix[i]-ix[j]];
                for (int l=0;l<j;l++) v-=b[i][l]*b[j][l];
                b[i][j]=v*b[j][j];
                w-=b[i][j]*b[i][j];
            }
            if (!(w>0.)) return false;
            b[i][i]=1./std::sqrt(w);
        }
        return true;
    }
};
extern "C" int screen(int m,const double *g,const Mask *p,int size,int keep,
                       double cutoff,int stop_early,Mask *out) {
    if (m<2 || m>maxm || keep<1 || size<0 || !(cutoff>0.)) return -1;
    using Entry=std::pair<double,Mask>;
    std::priority_queue<Entry> lowest;
    Block a{m,g,{}};
    for(int j=0;j<size;j++) {
        Mask mask=p[j];
        if ((mask>>(2*m-1)) || __builtin_popcountll(mask)!=m) return -1;
        for(int i=0;i<m;i++,mask&=mask-1) a.ix[i]=__builtin_ctzll(mask);
        if (a.above(cutoff)) continue;
        double b=0, c=cutoff;
        for(int r=0;r<48 && c-b>1.e-18;r++) {
            double mid=.5*(b+c);
            if (a.above(mid)) b=mid;
            else c=mid;
        }
        lowest.emplace(c,p[j]);
        if(int(lowest.size())>keep) lowest.pop();
        if(int(lowest.size())==keep) {
            if (stop_early) break;
            cutoff=lowest.top().first;
        }
    }
    int r=int(lowest.size());
    for(int i=r-1;i>=0;i--,lowest.pop()) out[i]=lowest.top().second;
    return r;
}
