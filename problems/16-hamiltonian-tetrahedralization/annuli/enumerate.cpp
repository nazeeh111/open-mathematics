// Independent exhaustive replay. Coordinates are physical sides 0,...,m-1.
// Each four-bit field is zero for an unused side or mate+1 otherwise.
// Build the actual cycle of 2*m vertices, not a symbolic gap transition.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif

using namespace std;
using Code = uint64_t;
constexpr int M = 11;
constexpr int words = 37;
using Set = array<Code, words>;
using Slots = array<int, M>;

int mate(Code p, int i) { return int((p >> (4*i)) & 15)-1; }
Code pair_code(int i, int j) { return (Code(j+1) << (4*i)) | (Code(i+1) << (4*j)); }

struct Info {
    int m, n, color, chi, potential, even, spare;
    bool planar, alternating;
    Slots x{}, q{}, gap{};
    explicit Info(Code p, int width) : m(width), n(0) {
        Slots label{};
        for (int i=0; i<m; ++i) if (mate(p,i)>=0) {
            label[i]=n; x[n++]=i;
        }
        int inv=0;
        planar=alternating=true;
        for (int a=0; a<n; ++a) {
            int j=mate(p,x[a]);
            assert(j>=0 && j<m && mate(p,j)==x[a] && j!=x[a]);
            q[a]=label[j];
            alternating &= ((a^q[a])&1)!=0;
            gap[a]=(x[(a+1)%n]+m-x[a]-1)%m;
            inv+=x[a];
        }
        for (int a=0; a<n; ++a) for (int b=a+1; b<n; ++b) {
            if (a<b && b<q[a] && q[a]<q[b]) planar=false;
            if (!(a%2) && !(b%2) && q[a]>q[b]) ++inv;
        }
        chi=inv%2;
        color=((m+n/2)%2 && alternating) ? chi : -1;
        even=spare=0;
        if (!planar) return;
        assert(alternating);
        // Count components with pairs (0,1), (2,3), ... .
        Slots seen{};
        for (int i=0; i<n; i+=2) {
            spare+=gap[i];
            if (seen[i]) continue;
            ++even;
            int j=i;
            do { seen[j]=1; j=q[j]^1; } while (j!=i);
        }
        potential=100000;
        for (int root=0; root<n; ++root) {
            int ht=0, cost=0;
            for (int d=0; d<n; ++d) {
                int i=(root+d)%n;
                ht+=(q[i]-root+n)%n>d ? 1 : -1;
                assert(ht>=0);
                cost+=(1+2*gap[i])*ht;
            }
            assert(ht==0);
            potential=min(potential,cost);
        }
    }
};

// Up to one unused edge at each vertex on a cycle. The inner matching
// supplies links between even vertices. The odd endpoints are read back.
Code ring(const Info& s, int mask) {
    int m=s.m, r=2*m;
    int off[2*M]={},deg[2*M]={},neighbor[2*M][2]={};
    auto join=[&](int u, int v) {
        assert(deg[u]<2 && deg[v]<2);
        neighbor[u][deg[u]++]=v;
        neighbor[v][deg[v]++]=u;
    };
    for (int i=0; i<s.n; ++i) {
        int a=2*s.x[i], b=(a+((mask>>i)&1 ? 1 : r-1))%r;
        if (off[b]) return 0;
        off[a]=b+1; off[b]=a+1;
        if (i<s.q[i]) join(a,2*s.x[s.q[i]]);
    }
    for (int u=0; u<r; ++u)
        if (off[u]!=(u+1)%r+1) join(u,(u+1)%r);
    int visited[2*M]={}, count=0;
    Code out=0;
    for (int u=1; u<r; u+=2) if (deg[u]==1 && !visited[u]) {
        int a=-1, b=u;
        do {
            assert(!visited[b]);
            visited[b]=1; ++count;
            if (deg[b]==1 && b!=u) break;
            int c=neighbor[b][neighbor[b][0]==a];
            a=b; b=c;
        } while (true);
        assert(b%2);
        out |= pair_code(u/2,b/2);
    }
    return count==r ? out : 0;
}

bool together(Code p, Code q, int m, int n) {
    int u=-1;
    for (int i=0; i<m; ++i) {
        if ((mate(p,i)<0)!=(mate(q,i)<0)) return false;
        if (mate(p,i)>=0) u=i;
    }
    int i=u, h=0;
    do { i=mate(q,mate(p,i)); h+=2; } while (i!=u);
    return h==n;
}

struct Audit {
    int m,k,n,h,limit;
    vector<Code> labels, caps;
    vector<Info> data;
    unordered_map<Code,int> id;
    vector<vector<int>> edges;
    vector<int> planar;
    uint64_t cnt=0;
    Audit(int width,int paths) : m(width), k(paths), n(2*k), h(m-n),
        limit(1<<n) {}
    void gen(int rem, Code p) {
        if (!rem) {
            int next=int(labels.size());
            assert(id.emplace(p,next).second);
            labels.push_back(p);
            data.emplace_back(p,m);
            if (data.back().planar) planar.push_back(next);
            return;
        }
        int i=countr_zero(unsigned(rem)); rem^=1<<i;
        for (int v=rem;v;v&=v-1) {
            int j=countr_zero(unsigned(v));
            gen(rem^(1<<j),p|pair_code(i,j));
        }
    }
    void prepare() {
        for (int s=1;s<(1<<m);++s)
            if (popcount(unsigned(s))==n) gen(s,0);
        edges.resize(labels.size());
        for (size_t i=0;i<labels.size();++i) {
            const auto& a=data[i];
            for (int t=0;t<limit;++t) {
                Code p=ring(a,t);
                if (!p) continue;
                int j=id.at(p);
                const auto& b=data[j];
                edges[i].push_back(j); ++cnt;
                bool shift=(!a.x[0] && !(t&1));
                if (a.alternating) {
                    assert(b.alternating);
                    assert((a.chi^b.chi)==((k-1+int(shift)*(m+k-1))&1));
                }
                if (a.planar) {
                    assert(b.planar && b.potential<=a.potential+2*h);
                    int total=k+1-a.even+a.spare;
                    assert((shift ? k+1+h-b.even-b.spare :
                            b.even+b.spare)==total);
                }
            }
        }
        // All cap matchings obtained by removing k mutually disjoint
        // edges of the end cycle, including both phases at n=m.
        for (int s=1;s<(1<<m);++s) {
            if (popcount(unsigned(s))!=k) continue;
            if (s&(((s<<1)|(s>>(m-1)))&((1<<m)-1))) continue;
            Code p=0;
            for (int i=0;i<m;++i) if (s>>i&1) {
                int j=(i+1)%m;
                while (!(s>>j&1)) j=(j+1)%m;
                p|=pair_code((i+1)%m,j);
            }
            assert(id.count(p)); caps.push_back(p);
        }
    }
    // Counts only for two small comparisons to the published enumerations.
    uint64_t tubes(int through, bool count) {
        vector<uint64_t> a(labels.size()), b(a.size());
        for (auto p:caps) a[id.at(p)]++;
        uint64_t total=0;
        for (int len=0;len<=through;++len) {
            total=0;
            fill(b.begin(),b.end(),0);
            for (size_t i=0; i<a.size(); ++i) if (a[i]) {
                for (Code p:caps)
                    if (together(labels[i],p,m,n)) total+=a[i];
                for (int j:edges[i]) b[j]=count ? b[j]+a[i] : 1;
            }
            bool expect=(k==1 || !h || len%2 ||
                         (k%2 && k-1<=len*h) || (!(h%2) && h<=len*(k-1)));
            assert((total>0)==expect);
            a.swap(b);
        }
        return total;
    }
    int stabilize() {
        assert(planar.size()<=64*words);
        vector<Set> a(labels.size()), b(labels.size());
        Set all{}, half[2]{};
        for (size_t i=0;i<planar.size();++i) {
            size_t j=planar[i],d=i/64;
            Code bit=Code(1)<<(i%64);
            all[d]|=bit;
            half[data[j].chi][d]|=bit;
            a[j][d]=bit;
        }
        bool prev=false;
        int last_bad=-1;
        for (int l=0;l<=50;++l) {
            bool yes=true;
            for (size_t i=0;i<a.size();++i) {
                int c=data[i].color;
                auto& expect=(c<0 ? all : half[c^((l*(k-1))%2)]);
                for (int d=0;d<words;++d) {
                    assert(!(a[i][d]&~expect[d]));
                    if (a[i][d]!=expect[d]) yes=false;
                }
                b[i].fill(0);
                for (int j:edges[i])
                    for (int d=0;d<words;++d) b[i][d]|=a[j][d];
            }
            if (!yes) last_bad=l;
            if (yes && prev) return last_bad+1;
            prev=yes; a.swap(b);
        }
        assert(false); return -1;
    }
};

int main() {
    uint64_t states=0,steps=0,pairs=0;
    cout<<"width paths all_states planar_targets transitions first_stable_length\n";
    for (int m=3;m<=M;++m) {
        uint64_t num=0;
        for (int k=1;2*k<=m;++k) {
            Audit a(m,k);
            a.prepare();
            a.tubes(14,false);
            if (m==5||m==6) {
                auto total=a.tubes(10-m,true);
                num+=total;
                if (m==6&&k==2) assert(total==1104);
            }
            if (k==1 || 2*k==m) continue;
            int d=a.stabilize();
            cout<<m<<' '<<k<<' '<<a.labels.size()<<' '<<a.planar.size()<<' '
                <<a.cnt<<' '<<d<<endl;
            states+=a.labels.size();
            steps+=a.cnt;
            pairs+=a.labels.size()*a.planar.size();
        }
        if (m==5||m==6) {
            cout<<"tube "<<m<<" x "<<(10-m)<<" total "<<num<<endl;
            assert(num==(m==5 ? 3040 : 1232));
        }
    }
    cout<<"totals "<<states<<' '<<steps<<' '<<pairs<<endl;
}
