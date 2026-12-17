// Local tests for changes on two positions, including a four-cycle.
// Build as C++17 with assertions. No command-line data or files are read.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
using namespace std;

struct State {
    // group[i] contains two men. holder[m] is the current woman of m.
    array<array<int,2>,4> group{};
    array<int,8> holder{};
    uint64_t visited=0;
    State() {
        for (int m=0;m<8;m++) {
            group[m/2][m%2]=m;
            holder[m]=m^1;
            visited|=uint64_t(3)<<(8*m+2*(m/2));
        }
    }
    // A length-four crossing followed by the two terminal marks.
    // The directions use opposite bijections. This is recorded as two
    // consecutive contacts with identical position sets for counting.
    bool longStep(int i,int j,int flip) {
        const auto a=group[i], b=group[j];
        uint64_t add=0;
        auto old=holder;
        for (int x:a) for (int y:b) {
            add |= uint64_t(1)<<(8*x+old[y]);
            add |= uint64_t(1)<<(8*y+old[x]);
        }
        if (visited & add) return false;
        visited|=add;
        for(int k=0;k<2;k++){
            holder[a[k]]=old[b[k^flip]];
            holder[b[k]]=old[a[k^flip^1]];
        }
        return true;
    }
    bool change(int i,int j,int flip) {
        const auto a=group[i], b=group[j];
        uint64_t add=0;
        for (int k=0;k<2;k++) {
            const int x=a[k],y=b[k^flip];
            add |= uint64_t(1)<<(8*x+holder[y]);
            add |= uint64_t(1)<<(8*y+holder[x]);
        }
        if (visited & add) return false;
        visited |= add;
        for (int k=0;k<2;k++) swap(holder[a[k]],holder[b[k^flip]]);
        group[i]={a[0],b[flip]};
        group[j]={a[1],b[1^flip]};
        return true;
    }
};

int positions;
array<int,13> frequency;
array<int,12> word;
int complete, anchored, chainWords;
array<int,5> limit;

// Reconstruct precedence from intersections, without maintaining reach
// information along the traversal. Bit i in below[j] includes j=i.
void check(int n) {
    frequency[n]++;
    if (positions==3) {
        assert(n<=4);
        return;
    }
    int below[12]{},top=0,initial=0;
    for (int j=0;j<n;j++) {
        below[j]=1<<j;
        for (int i=0;i<j;i++) if (word[i]&word[j]) below[j]|=below[i];
        if (below[j]==(1<<j)) initial|=1<<j;
        top=(top & ~below[j]) | (1<<j);
    }
    if (n==12) {
        complete++;
        assert(__builtin_popcount(unsigned(top))==2);
    }
    if (__builtin_popcount(unsigned(initial))!=2) return;
    // The first event uses positions 0,1. The other minimal event uses 2,3.
    int left=0, right=0;
    for (int j=0;j<n;j++) {
        if (word[j]==3 && (below[j]&~left)==(1<<j)) left|=1<<j;
        if (word[j]==12 && (below[j]&~right)==(1<<j)) right|=1<<j;
    }
    assert(1<=__builtin_popcount(unsigned(left)) && __builtin_popcount(unsigned(left))<=2);
    assert(1<=__builtin_popcount(unsigned(right)) && __builtin_popcount(unsigned(right))<=2);
    anchored++;
    int marked=left|right;
    for (int i=0;i<n;i++) if (!(marked>>i&1)) {
        for (int j=0;j<i;j++) if (!(marked>>j&1) && !(below[i]>>j&1)) return;
    }
    chainWords++;
    int r=__builtin_popcount(unsigned(marked));
    limit[r]=max(limit[r],n-r);
    assert(n<=6);
}

void extend(const State& s,int n) {
    check(n);
    for (int i=0;i<positions;i++) for (int j=i+1;j<positions;j++)
        for (int k=0;k<2;k++) {
            State next=s;
            if (next.change(i,j,k)) {
                assert(n<positions*(positions-1));
                word[n]=(1<<i)|(1<<j);
                extend(next,n+1);
            }
            next=s;
            if (next.longStep(i,j,k)) {
                assert(n+1<positions*(positions-1));
                word[n]=word[n+1]=(1<<i)|(1<<j);
                extend(next,n+2);
            }
        }
}

int main() {
    for (positions=3;positions<=4;positions++) {
        frequency.fill(0);
        State s;
        assert(s.change(0,1,0));
        word[0]=3;
        extend(s,1);
        // As for the ordinary first contact, exchanging the two labels
        // at position 1 removes the other choice of the first bijection.
        State w;
        assert(w.longStep(0,1,0));
        word[1]=3;
        extend(w,2);
        printf("positions %d nonempty",positions);
        for (int i=1;i<=positions*(positions-1);i++) printf(" %d",frequency[i]);
        puts("");
    }
    printf("complete %d two initial %d chain %d maxima %d %d %d\n",
           complete,anchored,chainWords,limit[2],limit[3],limit[4]);
}
