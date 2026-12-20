// Independent positive certificate reader. No data structures or subroutines
// shared with the search. See verification.md for the proof format.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Bits = uint32_t;
using Chunk = uint64_t;
constexpr int bound=15;
Bits one(int i) { return Bits(1)<<i; }
int first(Bits a) { return __builtin_ctz(a); }
int high(Bits a) { return 31-__builtin_clz(a); }
int parity(Bits a) { return __builtin_parity(a); }
void demand(bool b,const string& why) { if(!b) throw runtime_error(why); }
long long integer(istream& in, long long lo, long long hi) {
    long long x;
    if(!(in>>x) || x<lo || x>hi) throw runtime_error("integer outside proof format");
    return x;
}

struct Network {
    int n;
    vector<pair<int,int>> edges;
    vector<vector<int>> at;
    explicit Network(int v):n(v),at(n) {}
    explicit Network(const string& s):Network(int(s.at(0))-63) {
        demand(n>=5 && n<=bound, "order");
        int x=0,y=1;
        for(size_t k=1;k<s.size();++k) for(int sh=5;sh>=0 && y<n;--sh) {
            if(((s[k]-63)>>sh)&1) append(x,y);
            if(++x==y){x=0;++y;}
        }
        demand(y==n,"incomplete adjacency triangle");
        validate();
    }
    void append(int a,int b) {
        demand(a!=b,"loop");
        at[a].push_back(edges.size()); at[b].push_back(edges.size());
        edges.emplace_back(a,b);
    }
    void validate() const {
        demand(int(edges.size())==2*n,"edge count");
        for(auto& v:at) demand(v.size()==4,"incidence count");
    }
    int across(int v,int e) const {
        auto [a,b]=edges[e]; return v==a?b:a;
    }
    Network reduction(int v,int p) const {
        Network g(n-1);
        vector<int> label(n);
        int t=0;
        for(int i=0;i<n;++i) if(i!=v) label[i]=t++;
        for(auto [a,b]:edges) if(a!=v && b!=v) g.append(label[a],label[b]);
        vector<int> left;
        for(int j=0;j<4;++j) left.push_back(label[across(v,at[v][j])]);
        g.append(left[0],left[p+1]);
        left.erase(left.begin()+p+1);
        g.append(left[1],left[2]);
        g.validate();
        return g;
    }
};

// Last-to-first Kruskal forest and fundamental circuits. The sum of all n+1
// circuits is the full edge set. Drop the final circuit in the quotient.
struct Frame {
    Bits edge[2*bound]{},line[bound][3]{};
    vector<int> chord;
    explicit Frame(const Network& g) {
        vector<Bits> component(g.n);
        for(int v=0;v<g.n;++v) component[v]=one(v);
        Bits tree=0;
        for(int i=2*g.n-1;i>=0;--i) {
            auto [x,y]=g.edges[i];
            if(component[x]==component[y]) { chord.push_back(i); continue; }
            tree|=one(i);
            Bits both=component[x]|component[y];
            for(int j=0;j<g.n;++j) if(both&one(j)) component[j]=both;
        }
        demand(int(chord.size())==g.n+1,"disconnected graph");
        for(int j=0;j<g.n;++j) {
            int e=chord[j];
            auto [x,y]=g.edges[e];
            vector<int> parent(g.n,-1),q{x};
            parent[x]=-2;
            for(size_t k=0;k<q.size();++k) {
                int v=q[k];
                for(int i:g.at[v]) if(tree&one(i)) {
                    int w=g.across(v,i);
                    if(parent[w]==-1) { parent[w]=i; q.push_back(w); }
                }
            }
            edge[e]|=one(j);
            while(y!=x) {
                int i=parent[y];
                demand(i>=0,"missing path");
                edge[i]|=one(j); y=g.across(y,i);
            }
        }
        for(int v=0;v<g.n;++v) for(int p=0;p<3;++p)
            line[v][p]=edge[g.at[v][0]]^edge[g.at[v][p+1]];
    }
    Bits sign(Bits h) const {
        Bits z=parity(h)?one(chord.back()):0;
        while(h) { z|=one(chord[first(h)]); h&=h-1; }
        return z;
    }
};

// Backward elimination. A hyperplane with normal x covers the functionals
// orthogonal to x. Track consistency of the simultaneous equations h.x=1.
struct Matrix {
    Bits pivot[bound+1]{};
    bool push(Bits x) {
        while(x) {
            int j=high(x);
            if(!pivot[j]) { pivot[j]=x; return true; }
            x^=pivot[j];
        }
        return false;
    }
    bool contradiction() const { return pivot[0]==1; }
    int nullspace(int n,Bits* vectors) const {
        int d=0;
        for(int k=0;k<n;++k) if(!pivot[k]) {
            Bits a=one(k);
            for(int j=k+1;j<n;++j) if(parity(pivot[j]&a)) a|=one(j);
            vectors[d++]=a;
        }
        return d;
    }
};
struct Obligations {
    bool star[bound]{},smooth[bound][3]{};
    Matrix absent[bound][4];
    void include(int v,int p,Bits normal) {
        Matrix& m=absent[v][p];
        m.push((normal<<1)|1);
        if(m.contradiction()) {
            if(p==3) star[v]=true;
            else smooth[v][p]=true;
        }
    }
    bool independent(const Frame& f,Bits sites,Matrix& m) {
        while(sites) {
            int i=first(sites); sites&=sites-1;
            if(!m.push(f.line[i][0]) || !m.push(f.line[i][2])) return false;
        }
        return true;
    }
    void witness(int n,const Frame& f,Bits sites) {
        Matrix m;
        if(!independent(f,sites,m)) return;
        Bits z[bound]{};
        int dim=m.nullspace(n,z);
        if(dim!=(n%2 ? 1 : 2)) throw runtime_error("dictionary dimension");
        for(int v=0;v<n;++v) {
            if(sites&one(v)) {
                if(dim==1 && !star[v]) include(v,3,z[0]);
                continue;
            }
            int index[3];
            for(int p=0;p<3;++p) {
                Bits d=f.line[v][p];
                int a=parity(d&z[0]),b=parity(d&z[1]);
                index[p]=a+2*b;
                if(!index[p] || smooth[v][p]) continue;
                if(dim==1) smooth[v][p]=true;
                else include(v,p,(b?z[0]:0) ^ (a?z[1]:0));
            }
            if(dim==2 && !star[0] && index[0] && index[1] && index[2]) {
                // In addition to the first full basis, verify its complement.
                Matrix q;
                Bits other=(one(n)-1)^(sites|one(v));
                demand(independent(f,other,q),"complementary basis");
                for(int w=0;w<n;++w) star[w]=true;
            }
        }
    }
};

// Decode the transition word and trace every orbit. The edge list is labelled,
// so the two edges in a digon are distinct.
struct Circuits {
    vector<Bits> ring,vertices;
    int pair[bound]{};
    Circuits(const Network& g,int word) {
        int next[bound][2*bound]{};
        for(int v=0;v<g.n;++v) {
            pair[v]=word%3; word/=3;
            int k=pair[v]+1;
            for(int i=0;i<4;++i) next[v][g.at[v][i]]=g.at[v][i^k];
        }
        demand(!word,"long transition word");
        Bits free=(one(2*g.n)-1);
        while(free) {
            int start=first(free),v=g.edges[start].first,e=start;
            Bits used=0,seen=0;
            do {
                if(!(free&one(e)) || (seen&one(v)))
                    throw runtime_error("non-simple circuit");
                seen|=one(v); used|=one(e); free^=one(e);
                v=g.across(v,e); e=next[v][e];
            } while(e!=start);
            demand(v==g.edges[start].first,"open orbit");
            ring.push_back(used); vertices.push_back(seen);
        }
    }
};

struct Direct {
    const Network& g;
    Frame f;
    vector<Circuits> parts;
    vector<Bits> leftover;
    int blocks;
    using Table=vector<Chunk>;
    Table init;
    explicit Direct(const Network& graph,istream& data):g(graph),f(graph),blocks(max(1,int(one(g.n)/64))),init(blocks,~Chunk(0)) {
        int k=integer(data,1,100000);
        for(int i=0;i<k;++i) parts.emplace_back(g,integer(data,0,15000000));
        if(g.n<6) init[0]=(Chunk(1)<<one(g.n))-1;
    }

    // Enumerate all signings of the chords, pinning tree edges to zero and
    // choosing the last chord so that the total is even.
    void run(Bits roots) {
        vector<Table> unmet(3*g.n);
        for(int v=0;v<g.n;++v) if(roots&one(v))
            for(int j=0;j<3;++j) unmet[3*v+j]=init;
        Table notCovered=init;
        Chunk chars[64]{};
        for(int a=0;a<64;++a) for(int b=0;b<64;++b)
            if(parity(a&b)) chars[a]|=Chunk(1)<<b;
        for(auto& circuits:parts) {
            vector<Bits> equations;
            for(Bits c:circuits.ring) {
                Bits x=0;
                for(int j=0;j<g.n;++j)
                    if(bool(c&one(f.chord[j]))!=bool(c&one(f.chord.back()))) x|=one(j);
                equations.push_back(x);
            }
            for(int b=0;b<blocks;++b) {
                Chunk failures=0,odd[bound]{};
                for(size_t i=0;i<equations.size();++i) {
                    Bits a=equations[i];
                    odd[i]=chars[a&63];
                    if(parity((a>>6)&b)) odd[i]=~odd[i];
                    failures|=odd[i];
                }
                notCovered[b]&=failures;
                for(Bits t=roots;t;t&=t-1) {
                    int v=first(t); auto& row=unmet[3*v+circuits.pair[v]];
                    if(!row[b]) continue;
                    Chunk away=0;
                    for(size_t i=0;i<equations.size();++i)
                        if(!(circuits.vertices[i]&one(v))) away|=odd[i];
                    row[b]&=away;
                }
            }
        }
        for(auto& a:unmet) for(auto b:a) demand(!b,"unmet prescribed transition");
        for(int i=0;i<blocks;++i) {
            Chunk z=notCovered[i];
            while(z) {
                leftover.push_back(f.sign(64*i+__builtin_ctzll(z)));
                z&=z-1;
            }
        }
    }

    Bits repairs(Bits s) const {
        Bits through[bound]{},alone[bound]{};
        for(auto& c:parts) {
            vector<Bits> odd;
            for(size_t i=0;i<c.ring.size();++i)
                if(parity(s&c.ring[i])) odd.push_back(c.vertices[i]);
            if(odd.size()!=2) continue;
            Bits common=odd[0]&odd[1];
            for(Bits z=common;z;z&=z-1) {
                int v=first(z);
                through[v]|=one(c.pair[v]);
                if(common==one(v)) alone[v]|=one(c.pair[v]);
            }
        }
        Bits ans=0;
        for(int v=0;v<g.n;++v)
            if(through[v]==7 && __builtin_popcount(alone[v])>=2) ans|=one(v);
        return ans;
    }

    bool clique(Bits R,int size,bool omitLastTwo) const {
        Bits nb[bound]{};
        for(int i=0;i<2*g.n-(omitLastTwo?2:0);++i) {
            auto [v,w]=g.edges[i]; nb[v]|=one(w); nb[w]|=one(v);
        }
        auto find=[&](auto&& self,Bits a,int k)->bool {
            if(!k) return true;
            for(;a;a&=a-1) if(self(self,(a&(a-1))&nb[first(a)],k-1)) return true;
            return false;
        };
        return find(find,R,size);
    }

    // Base weights are one on old edges and zero on the shortcuts. A
    // discrepancy along a cycle of repairable vertices forces a real expansion.
    bool different(Bits R,Bits s) const {
        vector<int> colour(g.n,-1);
        for(int v=0;v<g.n;++v) if((R&one(v)) && colour[v]<0) {
            vector<int> q{v}; colour[v]=0;
            for(size_t i=0;i<q.size();++i) for(int e:g.at[q[i]]) {
                int w=g.across(q[i],e); if(!(R&one(w))) continue;
                int t=colour[q[i]]^int((s>>e)&1)^int(e<2*g.n-2);
                if(colour[w]<0) { colour[w]=t; q.push_back(w); }
                else if(colour[w]!=t) return true;
            }
        }
        return false;
    }

    // Only original edges. For the separate hexagon reduction we also
    // check that a smoothing exception has two unbalanced old triangles.
    int oldOddTriangles(Bits s) const {
        int sign[bound][bound]{};
        for(int e=0;e<2*g.n-2;++e) {
            auto [v,w]=g.edges[e];
            sign[v][w]=sign[w][v]=(s&one(e))?-1:1;
        }
        int total=0;
        for(int i=0;i<g.n;++i)for(int j=0;j<i;++j)for(int k=0;k<j;++k)
            if(sign[i][j]*sign[j][k]*sign[k][i]<0)++total;
        return total;
    }
};

struct Summary {
    long long atoms=0,direct=0,words=0,mainRepair=0,shortcutRepair=0,weak=0;
    void show(int n) const {
        cout<<n<<' '<<atoms<<' '<<direct<<' '<<words<<' '<<mainRepair<<' '<<shortcutRepair<<' '<<weak<<endl;
    }
};

// The verifier permits different subset dictionaries. All that matters is the
// size and rank of each used set and the resulting hyperplane cover.
void verify(const string& graph,const string& proof,const vector<Bits>& dict,Summary& result) {
    istringstream data(proof);
    string key;
    demand(bool(data>>key) && key==graph,"atom and proof mismatch");
    Network h(graph); Frame f(h); Obligations a;
    int prefix=integer(data,0,dict.size());
    for(int i=0;i<prefix;++i) a.witness(h.n,f,dict[i]);
    ++result.atoms;
    Bits roots=0;
    for(int v=0;v<h.n;++v) if(!a.star[v]) roots|=one(v);
    bool need=roots;
    for(int v=0;v<h.n;++v) for(bool b:a.smooth[v]) if(!b) need=true;
    if(need) ++result.direct;
    if(roots) {
        demand(integer(data,0,0)==0,"main record");
        Direct d(h,data); d.run(roots); result.words+=d.parts.size();
        for(Bits s:d.leftover) {
            demand(h.n==5,"unexpected main exception outside K5");
            Bits R=d.repairs(s);
            for(int r=0;r<h.n;++r) {
                demand(d.clique(R&~one(r),3,false),"missing repair triangle at main root");
                if(!d.clique(R&~one(r),4,false)) ++result.weak;
            }
            ++result.mainRepair;
        }
    }
    for(int v=0;v<h.n;++v) {
        bool unconditional=false;
        for(int p=0;p<3;++p) {
            if(a.smooth[v][p]) { unconditional=true; continue; }
            int id=1+3*v+p;
            integer(data,id,id);
            Network k=h.reduction(v,p);
            Direct d(k,data); d.run(0); result.words+=d.parts.size();
            if(d.leftover.empty()) unconditional=true;
            for(Bits s:d.leftover) {
                ++result.shortcutRepair;
                Bits R=d.repairs(s);
                demand(d.clique(R,3,true),"missing repair triangle after smoothing");
                demand(d.oldOddTriangles(s)>=2,"too few odd old triangles");
                if(!d.different(R,s)) ++result.weak;
            }
        }
        if(!unconditional) ++result.weak;
    }
    string more;
    demand(!(data>>more),"trailing certificate entries");
}

int main(int argc,char** argv) try {
    demand(argc==4,"usage: replay dictionary-directory atom-list proof-file");
    ifstream graphs(argv[2]),proof(argv[3]);
    demand(graphs && proof,"missing input");
    vector<Bits> table[bound+1];
    Summary results[bound+1];
    string g,s;
    while(getline(graphs,g)) {
        demand(!g.empty() && g[0]>=68 && g[0]<=63+bound,"bad atom");
        int n=int(g[0])-63;
        if(table[n].empty()) {
            ifstream file(string(argv[1])+"/"+to_string(n)+".txt");
            demand(bool(file),"missing dictionary");
            int i;
            while(file>>i) {
                demand(i>0 && i<int(one(n)) && __builtin_popcount(i)==(n-1)/2,"bad site set");
                table[n].push_back(i);
            }
            demand(file.eof() && !table[n].empty(),"dictionary parse failure");
        }
        demand(bool(getline(proof,s)),"missing proof");
        try { verify(g,s,table[n],results[n]); }
        catch(...) { cerr<<"at "<<g<<endl; throw; }
    }
    demand(graphs.eof() && !getline(proof,s) && proof.eof(),"record count");
    cout<<"order atoms direct words main-repairs shortcut-repairs weak"<<endl;
    for(int n=5;n<=bound;++n) if(results[n].atoms) {
        results[n].show(n);
        demand(results[n].weak==0,"incomplete local tests");
    }
    return 0;
} catch(const exception& ex) {
    cerr<<"replay: "<<ex.what()<<endl;
    return 1;
}
