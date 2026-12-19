// Short intervals of the order of full cuts, with no return to a partner.
// Build with C++17 and assertions enabled. There are no input files.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <array>
#include <cassert>
#include <cstdio>

namespace {
using Row = std::array<int, 8>;
constexpr int bit(int i) { return 1 << i; }
int count(int v) { return __builtin_popcount(unsigned(v)); }
int first(int v) { assert(v); return __builtin_ctz(unsigned(v)); }

struct Position {
    Row member{}, mate{}, seen{};

    explicit Position(int slots) {
        for (int i=0; i<2*slots; ++i) {
            member[i]=mate[i]=i;
            seen[i]=3 << (i-i%2);
        }
    }
    // Apply the cycle in which each man receives the next man's woman.
    // A failing tentative state is discarded by its caller.
    bool cycle(const Row& path, int k) {
        const auto before=mate;
        for (int i=0; i<k; ++i) {
            int a=path[i], w=before[path[(i+1)%k]];
            if (seen[a]&bit(w)) return false;
            seen[a]|=bit(w);
            mate[a]=w;
        }
        return true;
    }
};

struct Test {
    int slots, target, a, b;
    std::array<unsigned long long, 12> visits{};
    Row path{};
    unsigned long long between=0;

    // On four slots the word begins with a and b binary gates on two
    // disjoint pairs. Beyond those two blocks we require a chain.
    bool allowed(int t, int last, int mask) const {
        if (slots==3) return true;
        if (t<a) return mask==3;
        if (t<a+b) return mask==12;
        if (t==a+b) return (mask&3) && (mask&12);
        return (mask&last)!=0;
    }

    void extend(const Position& p, int t, int last, int spare) {
        assert(t<target);
        ++visits[t];
        for (int mask=1; mask<bit(slots); ++mask) {
            int d=count(mask);
            if (d<2 || 2*d>spare+4 || !allowed(t,last,mask)) continue;
            int men=0;
            for (int h=mask; h; h&=h-1) {
                int i=2*first(h);
                men|=bit(p.member[i])|bit(p.member[i+1]);
            }
            assert(count(men)==2*d);
            interior(p,t,spare+4-2*d,mask,men);
        }
    }

    void pair(const Position& p, int t, int spare, int mask, int men, int open) {
        if (!men) {
            assert(!open && t+1<target);
            extend(p,t+1,mask,spare);
            return;
        }
        int i=first(men), j=2*first(open);
        men^=bit(i);
        for (int h=men; h; h&=h-1) {
            int k=first(h);
            Position q=p;
            if (!q.cycle(Row{i,k},2)) continue;
            // The output positions are interchangeable. Use increasing
            // least member of a pair, then carry the names forward.
            q.member[j]=i;
            q.member[j+1]=k;
            pair(q,t,spare,mask,men^bit(k),open&(open-1));
        }
    }

    void list(const Position& p, int t, int spare, int mask, int men,
              int left, int length) {
        if (length>=2) {
            Position q=p;
            if (q.cycle(path,length)) {
                // An interior call uses the same path array.
                Row saved=path;
                interior(q,t,spare-length,mask,men);
                path=saved;
            }
        }
        if (length>=spare) return;
        for (int h=left; h; h&=h-1) {
            int i=first(h);
            if (length && i<path[0]) continue;
            path[length]=i;
            list(p,t,spare,mask,men,left^bit(i),length+1);
        }
    }

    void interior(const Position& p, int t, int spare, int mask, int men) {
        ++between;
        // A gate may have no intervening exchanges. Otherwise generate
        // every sequence within the remaining cost, even when a finer
        // cut could be inserted. The enlarged search is still empty.
        pair(p,t,spare,mask,men,mask);
        if (spare>=2) list(p,t,spare,mask,men,men,0);
    }

    void run() {
        int left=4*slots*(slots-1)-4*target;
        assert(left==4);
        extend(Position(slots),0,0,left);
        std::printf("slots %d first %d %d target %d local prefixes %llu levels",
                    slots,a,b,target,between);
        for (int i=0; i<=target; ++i) std::printf(" %llu",visits[i]);
        std::puts("");
        std::fflush(stdout);
    }
};
}

int main() {
    Test{3,5,0,0}.run();
    Test{4,11,1,1}.run();
    Test{4,11,1,2}.run();
    Test{4,11,2,1}.run();
    Test{4,11,2,2}.run();
    std::puts("all local tests passed");
}
