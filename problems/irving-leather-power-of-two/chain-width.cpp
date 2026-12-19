// Prefix search for the width bound. No input files.
// Compile as C++17 with assertions. The search remains complete without
// the early test on partial cycles (option --whole).
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <set>
#include <vector>

namespace {
constexpr int nmax = 9;
constexpr int depth = nmax * (nmax-1)/2;
using U = unsigned long long;
using Mask = unsigned;
using Trace = std::vector<Mask>;

struct Position {
    int mate[nmax], bestOn[nmax]{};
    Mask seen[nmax];
    int used = 0, cost = 0, best = 0;

    Position() {
        for (int i=0; i<nmax; ++i) {
            mate[i] = i;
            seen[i] = 1u << i;
        }
    }
};

// Bound the additional weighted length after consuming cost changes
// on u active labels. Combine adjacent thresholds from the top down.
int allowance(int q, int u, int cost) {
    assert(0<=cost && cost<=u*(u-1) && u>=1 && u<q);
    int x=0;
    for (int h=q-1; h>=u; h-=2) {
        x += h==u ? (h*(h-1)-cost)/2 : (h-1)*(h-2)+1-cost;
    }
    return x;
}

struct Search {
    int q, ceiling, target;
    bool whole;
    U visits=0, terminals=0;
    int cycle[depth][nmax]{};
    Mask mask[depth]{};
    int weight[depth]{}, score[depth]{};
    std::set<Trace> traces;
    Trace back;

    // Enumerate every marked sequence with consecutive members sharing
    // a man, ending at index i and with weight at least need.
    void recover(int i, int need) {
        back.push_back(mask[i]);
        need -= weight[i];
        if (need<=0) {
            traces.emplace(back.rbegin(),back.rend());
        }
        for (int j=i-1; j>=0; --j)
            if ((mask[i]&mask[j]) && score[j]>=need) recover(j,need);
        back.pop_back();
    }

    void visit(const Position& p, int t) {
        assert(t<=depth && p.cost>=2*t && p.cost<=p.used*(p.used-1));
        assert(p.best<=ceiling);
        ++visits;
        if (t && score[t-1]>=target) {
            ++terminals;
            assert(q==8);
            recover(t-1,target);
        }
        if (p.best + allowance(q,std::max(1,p.used),p.cost)<target) return;
        assert(t<depth);
        for (int i=0; i<=p.used && i<q-2; ++i) {
            cycle[t][0]=i;
            extend(p,t,1u<<i,1,std::max(p.used,i+1),p.bestOn[i]);
        }
    }

    // Current cycle is a directed path. Each appended man receives
    // the current partner of the previous man in that path.
    void extend(const Position& p,int t,Mask men,int length,int u,int prior) {
        const int *a=cycle[t];
        int last=a[length-1], w=p.mate[last];
        if (length>=2 && !(p.seen[a[0]]>>w&1)) {
            int gain=q-u, val=prior+gain, next=std::max(p.best,val);
            int cost=p.cost+length;
            // Any extra improvement on a line must be included in next.
            assert(cost<=u*(u-1) && val<=ceiling);
            if (next+allowance(q,u,cost)>=target) {
                Position child=p;
                child.used=u;
                child.cost=cost;
                child.best=next;
                for (int j=0; j<length; ++j) {
                    int i=a[j], v=p.mate[a[(j+length-1)%length]];
                    assert(!(child.seen[i]>>v&1));
                    child.seen[i] |= 1u<<v;
                    child.mate[i]=v;
                    child.bestOn[i]=val;
                }
                mask[t]=men;
                weight[t]=gain;
                score[t]=val;
                visit(child,t+1);
            }
        }
        if (length==q-1) return;
        // Start at the least label, introduce new men in order.
        for (int i=a[0]+1; i<=u && i<q-1; ++i) {
            if ((men>>i&1) || (p.seen[i]>>w&1)) continue;
            int v=std::max(u,i+1);
            if (!whole) {
                bool live=false;
                for (int b=v; b<q; ++b) {
                    // Closing on b labels requires at least b-v
                    // additional men besides the length+1 already chosen.
                    int cost=p.cost+length+1+(b-v);
                    if (cost<=b*(b-1) &&
                        p.best+(q-b)+allowance(q,b,cost)>=target) {
                        live=true;
                        break;
                    }
                }
                if (!live) continue;
            }
            cycle[t][length]=i;
            extend(p,t,men|(1u<<i),length+1,v,std::max(prior,p.bestOn[i]));
        }
    }

    void run(int t, int bound, bool all) {
        q=t;
        ceiling=bound;
        whole=all;
        target=q==8 ? 43 : ceiling+1;
        visit(Position(),0);
        std::printf("q %d ceiling %d visits %llu terminals %llu traces %zu\n",
                    q,ceiling,visits,terminals,traces.size());
        std::fflush(stdout);
        for (const auto& r : traces) {
            std::printf("trace");
            for (auto x:r) std::printf(" %u",x);
            std::printf("\n");
        }
    }
};
}
int main(int argc,char** argv) {
    bool all=argc==2 && std::strcmp(argv[1],"--whole")==0;
    assert(all || argc==1);
    for (auto [q,b]:std::vector<std::pair<int,int>>{{7,27},{8,44},{9,67},{10,98}})
        Search{}.run(q,b,all);
    std::puts("all prefix inequalities passed");
}
