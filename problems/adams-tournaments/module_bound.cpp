// c++ -O3 -std=c++17 module_bound.cpp -o module-check && ./module-check 9
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Graph = array<unsigned,9>;
using Profile = array<array<int64_t,10>,10>;
int count(unsigned s) {return __builtin_popcount(s);}
int first(unsigned s) {return __builtin_ctz(s);}

bool shortcutFreeOnTriangle(const Graph& out,int n) {
    for(int v=0;v<n;++v) for(unsigned t=out[v];t;t&=t-1) {
        int w=first(t);
        // Remove the two endpoints from the two possible intermediate sets.
        if(!(out[v]&~out[w]&~(1u<<w)) && (out[w]&~out[v]&~(1u<<v))) return true;
    }
    return false;
}

// Canonical adjacency bits with vertex 0 distinguished. Permute within
// invariant cells determined by degrees and adjacency to the distinguished vertex.
uint64_t key(const Graph& out,int n) {
    map<int,vector<int>> classes;
    for(int i=1;i<n;++i) classes[2*count(out[i])+((out[0]>>i)&1)].push_back(i);
    vector<vector<int>> groups;
    for(auto& entry:classes) groups.push_back(entry.second);
    uint64_t best=UINT64_MAX;
    vector<int> order{0};
    auto visit=[&](auto&& self,size_t g)->void{
        if(g==groups.size()) {
            uint64_t bits=0;
            for(int j=1;j<n;++j) for(int i=0;i<j;++i)
                bits=(bits<<1)|((out[order[i]]>>order[j])&1);
            best=min(best,bits); return;
        }
        auto group=groups[g];
        do {
            order.insert(order.end(),group.begin(),group.end());
            self(self,g+1);
            order.resize(order.size()-group.size());
        } while(next_permutation(group.begin(),group.end()));
    };
    visit(visit,0);
    return best;
}

struct Counts {Profile paths{}; array<int64_t,10> cycles{};};
Counts measure(const Graph& out,int n) {
    Counts ans;
    int bound=1<<n;
    vector<array<int64_t,9>> ends(bound);
    vector<int64_t> one(bound);
    vector<array<int64_t,10>> tuples(bound);
    tuples[0][0]=1;
    for(int s=1;s<bound;++s) {
        for(unsigned bits=s;bits;bits&=bits-1) {
            int v=first(bits), prev=s^(1<<v);
            if(!prev) ends[s][v]=1;
            for(unsigned tail=prev;tail;tail&=tail-1) {
                int u=first(tail);
                if(out[u]&(1u<<v)) ends[s][v]+=ends[prev][u];
            }
            one[s]+=ends[s][v];
        }
        int size=count(s);
        for(int t=s;t;t=(t-1)&s)
            for(int k=0;k<=count(s^t);++k)
                tuples[s][k+1]+=one[t]*tuples[s^t][k];
        for(int k=1;k<=size;++k) ans.paths[size][k]+=tuples[s][k];
    }
    // Root each cycle at its least vertex and grow its directed path.
    auto grow=[&](auto&& self,int root,int last,unsigned free,int len)->void{
        if(out[last]&(1u<<root)) ++ans.cycles[len];
        for(unsigned bits=free&out[last];bits;bits&=bits-1) {
            int v=first(bits);
            self(self,root,v,free^(1u<<v),len+1);
        }
    };
    for(int r=0;r<n;++r) grow(grow,r,r,(bound-1)&~((2u<<r)-1),1);
    return ans;
}

bool descends(Graph out,int n) {
    Counts base=measure(out,n);
    for(int v=0;v<n;++v) for(int w=v+1;w<n;++w) {
        out[v]^=1u<<w; out[w]^=1u<<v;
        Counts after=measure(out,n);
        out[v]^=1u<<w; out[w]^=1u<<v;
        bool ok=after.cycles[3]<base.cycles[3];
        for(int s=1;s<=n && ok;++s) {
            ok=after.cycles[s]<=base.cycles[s];
            for(int k=1;k<=s && ok;++k) ok=after.paths[s][k]<=base.paths[s][k];
        }
        if(ok) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    int limit=argc>1?atoi(argv[1]):8;
    if(limit<3 || limit>9) return 2;
    cout<<"order hard_encodings rooted_types\n";
    for(int n=3;n<=limit;++n) {
        set<uint64_t> seen;
        unsigned long hard=0;
        // In a strong hard tournament min outdegree >=3 by feedback.md and duality.
        for(int d=3;d<=(n-1)/2;++d) {
            Graph out{};
            vector<pair<int,int>> variable;
            for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
                if(!i && j>d) out[j]|=1u<<i;
                else {
                    out[i]|=1u<<j;
                    if(i && (j!=i+1 || i==d)) variable.emplace_back(i,j);
                }
            }
            for(unsigned k=0;k<(1u<<variable.size());++k) {
                if(k) {
                    auto [v,w]=variable[first(k)];
                    out[v]^=1u<<w; out[w]^=1u<<v;
                }
                bool degrees=true;
                for(int v=1;v<n;++v) {
                    int deg=count(out[v]);
                    if(deg<d || deg>n-4) {degrees=false;break;}
                }
                if(!degrees || shortcutFreeOnTriangle(out,n)) continue;
                ++hard;
                if(!seen.insert(key(out,n)).second) continue;
                if(!descends(out,n)) {
                    cerr<<"Failed profile test, outgoing masks";
                    for(int i=0;i<n;++i) cerr<<' '<<out[i];
                    cerr<<endl; return 1;
                }
            }
        }
        cout<<n<<' '<<hard<<' '<<seen.size()<<endl;
    }
}
