// Search for positive witnesses. The independent replayer does not import this file.
// Input: one simple quartic atom per line, graph6. Output: one proof per line.
// The table of subsets is a witness dictionary shared by graphs of the same order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Set = uint32_t;
using Word = uint64_t;
constexpr int N = 15;
constexpr Set bit(int i) { return Set(1)<<i; }
int head(Set x) { return __builtin_ctz(x); }
int pop(Set x) { return __builtin_popcount(x); }
int parity(Set x) { return __builtin_parity(x); }
void check(bool x) { if (!x) throw runtime_error("witness search invariant"); }

struct Graph {
    int n, m=0;
    int a[2*N]{}, b[2*N]{};
    Set star[N]{};
    explicit Graph(int n):n(n){}
    void edge(int u,int v) {
        check(u!=v && m<2*n);
        a[m]=u; b[m]=v; star[u]|=bit(m); star[v]|=bit(m); ++m;
    }
    explicit Graph(const string& s):n(s.at(0)-63) {
        check(n>=5 && n<=N);
        int k=0;
        for(int j=1;j<n;++j) for(int i=0;i<j;++i,++k)
            if((s.at(1+k/6)-63)&(32>>(k%6))) edge(i,j);
        check(m==2*n);
        for(int i=0;i<n;++i) check(pop(star[i])==4);
    }
    Set all() const { return bit(m)-1; }
    int other(int v,int e) const { return v^a[e]^b[e]; }
    Set pairMask(int v,int p) const {
        Set f=star[v], g=f&(f-1);
        for(int j=0;j<p;++j) g&=g-1;
        return (f&-f)|(g&-g);
    }
    int pairing(int v,Set cycle) const {
        for(int p=0;p<3;++p) if(pop(pairMask(v,p)&cycle)!=1) return p;
        throw runtime_error("invalid pairing");
    }
    Graph smooth(int v,int p) const {
        Graph h(n-1);
        auto label=[v](int u){return u-(u>v);};
        for(int i=0;i<m;++i) if(!(star[v]&bit(i))) h.edge(label(a[i]),label(b[i]));
        Set f=pairMask(v,p);
        for(Set e:{f,f^star[v]})
            h.edge(label(other(v,head(e))),label(other(v,head(e&(e-1)))));
        check(h.m==2*h.n);
        return h;
    }
};

// The two occurrences of v on the Euler tour have a common jump x_v.
// The xor of the two incoming bits is x_v plus the interlacing jumps.
struct Coordinates {
    Set line[N][3]{};
    explicit Coordinates(const Graph& g) {
        Set unused=g.all();
        int walk[2*N+1]{},sp=1,word[2*N+1],len=0;
        while(sp) {
            int v=walk[sp-1]; Set e=g.star[v]&unused;
            if(e) { walk[sp++]=g.other(v,head(e)); unused^=e&-e; }
            else { word[len++]=v; --sp; }
        }
        check(len==g.m+1);
        Set val[2*N]{},cur=0;
        for(int i=0;i<g.m;++i) {
            int v=word[i],w=word[i+1];
            cur^=bit(v);
            Set e=g.star[v]&g.star[w]; check(pop(e)==1);
            val[head(e)]=cur;
        }
        check(!cur);
        for(int v=0;v<g.n;++v) for(int p=0;p<3;++p) {
            Set z=g.pairMask(v,p);
            line[v][p]=val[head(z)]^val[head(z&(z-1))];
        }
    }
};

struct Basis {
    Set row[N+1]{};
    Set reduce(Set x) const {
        while(x && row[head(x)]) x^=row[head(x)];
        return x;
    }
    bool add(Set x) {
        x=reduce(x); if(!x) return false;
        row[head(x)]=x; return true;
    }
    Set kernel(int n) const { // Called only at rank n-1.
        Set w=0;
        for(int i=n-1;i>=0;--i) if(!row[i] || parity(w&row[i])) w|=bit(i);
        return w;
    }
};
struct Cover {
    Basis affine;
    bool full=false;
    void include(Set normal,int n) {
        if(full) return;
        Set v=affine.reduce(normal|bit(n));
        if(v==bit(n)) full=true;
        else if(v) affine.add(v);
    }
};

vector<Set> masks(int n) {
    vector<Set> list;
    for(Set s=0;s<bit(n);++s) if(pop(s)==(n-1)/2) list.push_back(s);
    uint32_t state=4561;
    for(int j=int(list.size())-1;j>0;--j) {
        state=1664525u*state+1013904223u;
        swap(list[j],list[state%(j+1)]);
    }
    return list;
}
struct LinearSearch {
    Cover root[N],sm[N][3];
    int used=0;
    bool done(int n) const {
        for(int v=0;v<n;++v) {
            if(!root[v].full) return false;
            for(auto& q:sm[v]) if(!q.full) return false;
        }
        return true;
    }
    LinearSearch(const Graph& g,const vector<Set>& list) {
        int n=g.n;
        Coordinates c(g);
        for(Set s:list) {
            if(used%16==0 && done(n)) return;
            ++used;
            Basis b;
            bool independent=true;
            for(Set z=s;z;z&=z-1) {
                auto p=c.line[head(z)];
                if(!b.add(p[0]) || !b.add(p[1])) { independent=false; break; }
            }
            if(!independent) continue;
            if(n%2) {
                Set w=b.kernel(n);
                for(Set z=s;z;z&=z-1) root[head(z)].include(w,n);
                for(Set z=(bit(n)-1)^s;z;z&=z-1) {
                    int v=head(z);
                    for(int j=0;j<3;++j) if(parity(w&c.line[v][j])) sm[v][j].full=true;
                }
            } else {
                for(Set z=(bit(n)-1)^s;z;z&=z-1) {
                    int v=head(z);
                    if(!root[0].full && b.reduce(c.line[v][0]) && b.reduce(c.line[v][1])
                                     && b.reduce(c.line[v][2])) {
                        // A full basis. Its complementary sites form a full basis too.
                        for(int j=0;j<n;++j) root[j].full=true;
                    }
                    for(int p=0;p<3;++p) if(!sm[v][p].full) {
                        Set u=b.reduce(c.line[v][p]); if(!u) continue;
                        b.row[head(u)]=u;
                        sm[v][p].include(b.kernel(n),n);
                        b.row[head(u)]=0;
                    }
                }
            }
        }
    }
};

// Fallback for any obligations the rank test left open. A transition word is
// the base-three integer sum_v (partner of incidence 0 at v minus 1) * 3^v.
struct Partition {
    int trit=0;
    vector<Set> cycles;
};
struct Partitions {
    const Graph& g;
    vector<Partition> list;
    vector<Set> current;
    explicit Partitions(const Graph& g):g(g) {
        enumerate(g.all());
        stable_sort(list.begin(),list.end(),[](auto& x,auto& y){return x.cycles.size()<y.cycles.size();});
    }
    void enumerate(Set f) {
        if(!f) {
            int word=0;
            for(int v=g.n-1;v>=0;--v) for(Set c:current) if(c&g.star[v]) {
                word=3*word+g.pairing(v,c);
                break;
            }
            list.push_back({word,current}); return;
        }
        int e=head(f);
        path(f,bit(e),bit(g.a[e]),g.a[e],g.b[e]);
    }
    void path(Set f,Set c,Set seen,int start,int v) {
        if(v==start) {
            current.push_back(c); enumerate(f^c); current.pop_back(); return;
        }
        if(seen&bit(v)) return;
        for(Set z=g.star[v]&f&~c;z;z&=z-1) {
            int e=head(z);
            path(f,c|bit(e),seen|bit(v),start,g.other(v,e));
        }
    }
};

// For the large even-order smoothings a single constructive query is much
// cheaper than materializing every partition. Ask for an uncovered signing
// and use the answer for all the other signings it covers as well.
struct Construct {
    const Graph& g;
    Set sign;
    Partition witness;
    Construct(const Graph& graph,Set s):g(graph),sign(s){}
    bool search(Set left) {
        if(!left) {
            for(int i=g.n-1;i>=0;--i) for(Set c:witness.cycles) if(c&g.star[i]) {
                witness.trit=3*witness.trit+g.pairing(i,c); break;
            }
            return true;
        }
        int e=head(left);
        for(Set z=left;z;z&=z-1) {
            int i=head(z);
            if(pop(g.star[g.a[i]]&left)==2 || pop(g.star[g.b[i]]&left)==2) {
                e=i; break;
            }
        }
        return grow(left,bit(e),bit(g.a[e]),g.a[e],g.b[e]);
    }
    bool grow(Set left,Set c,Set seen,int start,int v) {
        if(start==v) {
            if(parity(c&sign)) return false;
            witness.cycles.push_back(c);
            if(search(left^c)) return true;
            witness.cycles.pop_back();
            return false;
        }
        if(seen&bit(v)) return false;
        for(Set z=g.star[v]&left&~c;z;z&=z-1) {
            int e=head(z);
            if(grow(left,c|bit(e),seen|bit(v),start,g.other(v,e))) return true;
        }
        return false;
    }
};

struct Covers {
    const Graph& g;
    int blocks;
    vector<vector<Word>> missing;
    Set basis[2*N]{};
    Word pat[64]{};
    vector<int> useful;
    vector<Set> residual;
    int incomplete=0;
    Covers(const Graph& g,Set rootMask, bool needStrong):g(g) {
        blocks=max(1,int(bit(g.n)/64));
        missing.resize(3*g.n+1);
        for(int j=0;j<=3*g.n;++j) if(j==3*g.n?needStrong:bool(rootMask&bit(j/3))) {
            missing[j].assign(blocks,~Word(0)); ++incomplete;
        }
        // Gauge away the tree edges and set the last chord by total parity.
        Set vis=1,t=0;
        while(pop(vis)<g.n) {
            Set old=vis;
            for(int e=0;e<g.m;++e) if(((vis>>g.a[e])^(vis>>g.b[e]))&1) {
                t|=bit(e); vis|=bit(g.a[e])|bit(g.b[e]);
            }
            check(old!=vis);
        }
        int j=0;
        for(Set z=t^g.all();z;z&=z-1) basis[head(z)]=(z&(z-1))?bit(j++):bit(g.n)-1;
        for(int i=0;i<64;i++) for(int k=0;k<64;k++)
            if(parity(i&k)) pat[i]|=Word(1)<<k;
        if(!rootMask && g.n>=14) {
            while(incomplete) {
                int block=0;
                while(!missing[3*g.n][block]) ++block;
                Set index=64*block+__builtin_ctzll(missing[3*g.n][block]),sign=0;
                for(int e=0;e<g.m;++e) if(parity(index&basis[e])) sign|=bit(e);
                Construct attempt(g,sign);
                if(!attempt.search(g.all())) break;
                check(consume(attempt.witness,0));
                useful.push_back(attempt.witness.trit);
            }
            if(!incomplete) return;
        }
        Partitions all(g);
        for(auto& part:all.list) {
            if(!incomplete) break;
            if(consume(part,rootMask)) useful.push_back(part.trit);
        }
        for(int i=0;i<3*g.n;++i) check(missing[i].empty());
        if(!missing[3*g.n].empty()) {
            for(Set s=0;s<bit(g.n);++s) if(missing[3*g.n][s/64]>>(s%64)&1) {
                Set sign=0;
                for(int e=0;e<g.m;++e) if(parity(basis[e]&s)) sign|=bit(e);
                residual.push_back(sign);
                // Include sufficient local partitions to audit all repair choices.
                repairs(all,sign);
            }
        }
        sort(useful.begin(),useful.end());
        useful.erase(unique(useful.begin(),useful.end()),useful.end());
    }
    void repairs(const Partitions& all,Set sign) {
        Set already[N]{},disjoint[N]{};
        for(auto& part:all.list) {
            Set u=0,w=0; int cnt=0;
            for(Set c:part.cycles) if(parity(c&sign)) { w=u; u=c; ++cnt; }
            if(cnt!=2) continue;
            Set meet=0;
            for(int v=0;v<g.n;++v) if((g.star[v]&u)&&(g.star[v]&w)) meet|=bit(v);
            for(Set z=meet;z;z&=z-1) {
                int v=head(z); Set p=bit(g.pairing(v,u));
                if(!(p&already[v]) || (pop(meet)==1 && !(p&disjoint[v]))) useful.push_back(part.trit);
                already[v]|=p;
                if(pop(meet)==1) disjoint[v]|=p;
            }
        }
    }
    bool cover(int j,const Set* eq,int count) {
        auto& todo=missing[j];
        if(todo.empty()) return false;
        bool change=false,remain=false;
        for(int k=0;k<blocks;++k) if(todo[k]) {
            Word a=todo[k];
            for(int i=0;i<count && a;++i) a&=pat[eq[i]&63] ^ (parity(eq[i]&(k<<6)) ? Word(0) : ~Word(0));
            if(a) { todo[k]^=a; change=true; }
            if(todo[k]) remain=true;
        }
        if(!remain) { todo.clear(); --incomplete; }
        return change;
    }
    bool consume(const Partition& part,Set rootMask) {
        Set labels[N]{},eq[N]{};
        int k=0;
        for(Set c:part.cycles) {
            for(Set z=c;z;z&=z-1) labels[k]^=basis[head(z)];
            ++k;
        }
        bool useful=cover(3*g.n,labels,k-1);
        for(Set z=rootMask;z;z&=z-1) {
            int v=head(z),n=0,p=-1;
            for(int j=0;j<k;++j) {
                Set c=part.cycles[j];
                if(g.star[v]&c) p=g.pairing(v,c);
                else eq[n++]=labels[j];
            }
            check(p>=0 && n==k-2);
            useful|=cover(3*v+p,eq,n);
        }
        return useful;
    }
    void write(ostream& out,int id) const {
        out<<' '<<id<<' '<<useful.size();
        for(int c:useful) out<<' '<<c;
        if(!residual.empty()) {
            cerr<<" repair "<<id<<" residues "<<residual.size();
        }
    }
};

int main(int argc,char** argv) try {
    if(argc==3 && string(argv[1])=="--dictionary") {
        int n=stoi(argv[2]); check(5<=n && n<=N);
        for(Set v:masks(n)) cout<<v<<'\n';
        return 0;
    }
    check(argc==1);
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string word;
    vector<Set> table[N+1];
    int total=0,raw=0;
    while(getline(cin,word)) {
        Graph h(word); int n=h.n;
        if(table[n].empty()) table[n]=masks(n);
        LinearSearch todo(h,table[n]);
        cout<<word<<' '<<todo.used;
        bool direct=!todo.done(n);
        if(direct) {
            ++raw;
            cerr<<word;
            Set f=0;
            for(int v=0;v<n;++v) if(!todo.root[v].full) f|=bit(v);
            if(f) Covers(h,f,true).write(cout,0);
            for(int v=0;v<n;++v) for(int p=0;p<3;++p)
                if(!todo.sm[v][p].full) Covers(h.smooth(v,p),0,true).write(cout,1+3*v+p);
            cerr<<'\n';
        }
        cout<<'\n';
        ++total;
    }
    check(cin.eof() && bool(cout));
    cerr<<"certified input "<<total<<" direct "<<raw<<endl;
    return 0;
} catch(const exception& ex) {
    cerr<<ex.what()<<endl;
    return 1;
}
