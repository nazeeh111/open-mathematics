// Check complete rankings directly, with no rotation or ideal input.
// C++17 with assertions enabled.
#ifdef NDEBUG
#error Use a build with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <set>
#include <vector>
using namespace std;

template<size_t N>
using Perm = array<int,N>;

template<size_t N>
Perm<N> identity() {
    Perm<N> a{};
    iota(a.begin(),a.end(),0);
    return a;
}

template<size_t N>
struct Test {
    // Ranks, best zero. Both input orders list the most preferred first.
    array<Perm<N>,N> m{}, w{};
    Perm<N> assigned{};
    array<bool,N> used{};
    array<array<bool,N>,N> reached{};
    uint64_t total=0, nodes=0;
    explicit Test(const vector<Perm<N>>& rounds) {
        for (auto a : rounds) {
            sort(a.begin(),a.end());
            assert(a==identity<N>());
        }
        for (auto& r:m) r.fill(-1);
        for (auto& r:w) r.fill(-1);
        int k=static_cast<int>(rounds.size());
        for (int t=0;t<k;t++) for (size_t i=0;i<N;i++) {
            int j=rounds[t][i];
            assert(m[i][j]==-1 && w[j][i]==-1);
            m[i][j]=t;
            w[j][i]=k-1-t;
        }
        for (auto side:{&m,&w}) for (auto& r:*side) {
            int q=k;
            for (int& e:r) if (e==-1) e=q++;
            auto a=r;
            sort(a.begin(),a.end());
            assert(a==identity<N>());
        }
    }
    bool block(size_t i,int a,size_t j,int b) const {
        // Man i, assigned to a, and woman b, assigned to j.
        return m[i][b]<m[i][a] && w[b][i]<w[b][j];
    }
    void accept() {
        total++;
        for (size_t i=0;i<N;i++) reached[i][assigned[i]]=true;
    }
    void all() {
        assigned=identity<N>();
        do {
            nodes++;
            bool ok=true;
            for (size_t i=0;i<N && ok;i++) for (size_t j=0;j<N;j++) {
                if (block(i,assigned[i],j,assigned[j])) {
                    ok=false;
                    break;
                }
            }
            if (ok) accept();
        } while (next_permutation(assigned.begin(),assigned.end()));
    }
    // Keep exactly those partial assignments with no blocking pair among
    // the already assigned couples. A fixed block survives every extension.
    void extend(size_t i=0) {
        nodes++;
        if (i==N) {
            accept();
            return;
        }
        for (int j=0;j<static_cast<int>(N);j++) if (!used[j]) {
            bool ok=true;
            for (size_t k=0;k<i;k++) {
                if (block(i,j,k,assigned[k]) || block(k,assigned[k],i,j)) {
                    ok=false;
                    break;
                }
            }
            if (!ok) continue;
            assigned[i]=j;
            used[j]=true;
            extend(i+1);
            used[j]=false;
        }
    }
    void check(uint64_t count,int partners) const {
        assert(total==count);
        for (size_t i=0;i<N;i++) for (size_t j=0;j<N;j++)
            assert(reached[i][j]==(m[i][j]<partners));
    }
};

template<size_t N>
void binary(size_t steps,uint64_t answer) {
    vector<Perm<N>> r;
    for (size_t t=0;t<steps;t++) {
        auto a=identity<N>();
        for (int& e:a) e^=int(t);
        r.push_back(a);
    }
    Test<N> check(r);
    if (N<=8) check.all(); else check.extend();
    check.check(answer,int(steps));
    printf("xor %zu partners %zu stable %llu nodes %llu\n",N,steps,
           (unsigned long long)check.total,(unsigned long long)check.nodes);
}

using Profile=array<Perm<8>,8>;

Profile canon(const Profile& p) {
    // The initial pairs have matching labels. The first swaps are fixed.
    // Both shores must therefore use the same relabeling, preserving units.
    Profile best=p;
    auto u=identity<4>();
    do {
        for (int mask=0;mask<16;mask++) {
            Perm<8> f{};
            for (int i=0;i<8;i++)
                f[i]=2*u[i/2]+((i&1)^((mask>>(i/2))&1));
            Profile q{};
            for (int t=0;t<8;t++) for (int i=0;i<8;i++) q[t][f[i]]=f[p[t][i]];
            best=min(best,q);
        }
    } while (next_permutation(u.begin(),u.end()));
    return best;
}

int main() {
    binary<2>(2,2);
    binary<4>(3,7);
    binary<4>(4,10);
    binary<8>(8,268);
    set<Profile> examples,reduced;
    uint64_t tests=0;
    for (int i=1;i<4;i++) for (int j=1;j<4;j++) if (i!=j) {
        for (int mask=0;mask<64;mask++) {
            Profile p{};
            p[0]=identity<8>();
            int k=0;
            for (int t=1;t<8;t++) {
                p[t]=p[t-1];
                if (t%2) {
                    for (int l=0;l<8;l+=2) swap(p[t][l],p[t][l+1]);
                } else {
                    for (int a=0;a<4;a++) {
                        int b=a^(t==4?j:i);
                        if (b<a) continue;
                        int s=(mask>>k++)&1;
                        for (int h=0;h<2;h++)
                            swap(p[t][2*a+h],p[t][2*b+(h^s)]);
                    }
                }
            }
            assert(k==6);
            Test<8> q(vector<Perm<8>>(p.begin(),p.end()));
            q.all();
            q.check(268,8);
            assert(q.nodes==40320);
            tests+=q.nodes;
            assert(examples.insert(p).second);
            reduced.insert(canon(p));
        }
    }
    assert(examples.size()==384 && reduced.size()==6);
    printf("profiles %zu assignments %llu classes %zu\n",
           examples.size(),(unsigned long long)tests,reduced.size());
    binary<16>(16,195472);
}
