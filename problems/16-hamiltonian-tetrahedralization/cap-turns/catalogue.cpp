// Exact boundary profiles of stacked disks with distinct paired triangles.
// C++17, standard library only. Assertions must be enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for the finite proof
#endif

namespace {
using Word = std::uint64_t;
using Pairing = std::array<int,6>;
int bit(int m,int j) { return (m>>j)&1; }
int size(int m) { return bit(m,0)+bit(m,1)+bit(m,2); }
int length(int m) { return 3+size(m); }

std::vector<Pairing> codes[8];
std::map<Pairing,int> number[8];

void alphabet(int m) {
    Pairing q;
    q.fill(-1);
    // Leave the next unused site alone or join it to a later site.
    auto extend=[&](auto&& self,int i)->void {
        while(i<length(m) && q[i]!=-1) ++i;
        if(i==length(m)) {
            if(*std::max_element(q.begin(),q.end())<0) return;
            int j=int(codes[m].size());
            assert(j<63 && !number[m].count(q));
            number[m][q]=j;
            codes[m].push_back(q);
            return;
        }
        self(self,i+1);
        for(int j=i+1;j<length(m);++j) if(q[j]==-1) {
            bool crosses=false;
            for(int k=i+1;k<j;++k) if(q[k]>=0 && q[k]<i) crosses=true;
            if(crosses) continue;
            q[i]=j;
            q[j]=i;
            self(self,i+1);
            q[i]=q[j]=-1;
        }
    };
    extend(extend,0);
    constexpr std::size_t expected[] = {3,8,20,50};
    assert(codes[m].size()==expected[size(m)]);
}

Word leaf(int m) {
    if(m==0) return 7;
    if(size(m)>1) return 0;
    int i=m==1 ? 0 : m==2 ? 1 : 2;
    Word out=0;
    for (const char* p:{"01","02","31","32","0312"}) {
        Pairing q;
        q.fill(-1);
        while(*p) {
            int a=(*p++-'0'+i)%4;
            int b=(*p++-'0'+i)%4;
            q[a]=b;
            q[b]=a;
        }
        out |= Word(1)<<number[m].at(q);
    }
    return out;
}

struct Rule {
    int child[3]{};
    struct Row {Word left, middle, right, result;};
    std::vector<Row> rows;

    void init(int m,int r) {
        int mapping[3][6]{}, base=0;
        for(int i=0;i<3;++i) {
            int next=(i+1)%3, k=0;
            child[i]=bit(m,i)+2*bit(r,next)+4*bit(r,i);
            // Boundary slots from 0, spoke slots from 6,8,10.
            for(int a=0;a<=bit(m,i);++a) mapping[i][k++]=base++;
            for(int a=0;a<=bit(r,next);++a) mapping[i][k++]=6+2*next+a;
            for(int a=bit(r,i);a>=0;--a) mapping[i][k++]=6+2*i+a;
            assert(k==length(child[i]));
        }
        assert(base==length(m));
        for(int i=0;i<int(codes[child[0]].size());++i)
        for(int j=0;j<int(codes[child[1]].size());++j)
        for(int k=0;k<int(codes[child[2]].size());++k) {
            const int picked[]={i,j,k};
            int adj[12][2]{},degree[12]{};
            for(int a=0;a<3;++a) {
                const auto& p=codes[child[a]][picked[a]];
                for(int b=0;b<length(child[a]);++b) if(p[b]>=0) {
                    int x=mapping[a][b];
                    assert(degree[x]<2);
                    adj[x][degree[x]++]=mapping[a][p[b]];
                }
            }
            bool okay=true;
            for(int x=6;x<12;++x) if(degree[x]==1) okay=false;
            if(!okay) continue;
            Pairing out;
            out.fill(-1);
            bool seen[12]{};
            for(int x=0;x<base;++x) if(degree[x] && out[x]<0) {
                seen[x]=true;
                int u=x,v=adj[x][0];
                while(v>=6) {
                    assert(!seen[v]);
                    seen[v]=true;
                    int w=adj[v][0]==u ? adj[v][1] : adj[v][0];
                    u=v;
                    v=w;
                }
                assert(!seen[v]);
                seen[v]=true;
                out[x]=v;
                out[v]=x;
            }
            // A nonempty component disjoint from the exterior is a cycle.
            for(int x=6;x<12;++x) if(degree[x] && !seen[x]) okay=false;
            if(okay) rows.push_back({Word(1)<<i,Word(1)<<j,Word(1)<<k,
                                      Word(1)<<number[m].at(out)});
        }
    }
    Word combine(Word a,Word b,Word c) const {
        Word q=0;
        for(const auto& t:rows)
            if((a&t.left) && (b&t.middle) && (c&t.right)) q|=t.result;
        return q;
    }
};

Rule rules[8][8];

struct Entry {int cost; Word options;};
using States=std::array<std::vector<Entry>,8>;

// A less expensive subset suffices for finding a counterexample.
bool redundant(const std::vector<Entry>& L,Word q) {
    for(const auto& a:L) if((a.options&q)==a.options) return true;
    return false;
}
void admit(std::set<Word>& layer,Word p) {
    for(auto q:layer) if((q&p)==q) return;
    for(auto it=layer.begin();it!=layer.end();)
        if((*it&p)==p) it=layer.erase(it);
        else ++it;
    layer.insert(p);
}

bool grow(States& S,int bound,int m) {
    std::set<Word> layer;
    for(const auto& r:rules[m]) {
        for(const auto& x:S[r.child[0]]) {
            if(x.cost>bound) break;
            for(const auto& y:S[r.child[1]]) {
                if(x.cost+y.cost>bound) break;
                for(const auto& z:S[r.child[2]]) {
                    int s=x.cost+y.cost+z.cost;
                    if(s>bound) break;
                    if(s<bound) continue;
                    Word q=r.combine(x.options,y.options,z.options);
                    if(!redundant(S[m],q)) admit(layer,q);
                }
            }
        }
    }
    for(auto p:layer) S[m].push_back({bound,p});
    return !layer.empty();
}

void check(bool countTriangles,int limit) {
    States S;
    for(int i=0;i<8;++i) if(leaf(i))
        S[i].push_back({int(countTriangles)+size(i),leaf(i)});
    std::array<int,3> first{-1,-1,-1};
    for(int q=0;q<=limit;++q) {
        bool changed;
        do {
            changed=false;
            for(int m=0;m<8;++m) {
                if((q+size(m))%2!=int(countTriangles)) continue;
                changed= grow(S,q,m) || changed;
                if(m==0 && !S[0].empty() && !S[0].back().options) break;
            }
            for(const auto& entry:S[0]) {
                assert(entry.options<8);
                int c=size(int(entry.options));
                for(int t=c;t<3;++t) if(first[t]<0 && entry.cost<=q) first[t]=q;
            }
            if(first[0]>=0) break;
        } while(changed && !countTriangles);
        if(first[0]>=0) break;
    }
    const std::array<int,3> expected=countTriangles
        ? std::array<int,3>{45,27,19} : std::array<int,3>{14,8,6};
    assert(first==expected);
    std::cout<<(countTriangles ? "Disk triangles" : "Even subdivisions")
             <<", thresholds for losing 1, 2, 3 turns:";
    for(int i=2;i>=0;--i) std::cout<<' '<<(countTriangles?first[i]:first[i]/2);
    std::cout<<'\n';
}
} // namespace

int main() {
    for(int i=0;i<8;++i) alphabet(i);
    for(int m=0;m<8;++m)
        for(int r=0;r<8;++r) rules[m][r].init(m,r);
    check(true,45);
    check(false,14);
}
