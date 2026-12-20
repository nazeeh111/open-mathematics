// Generate the finite tables for bipartite expansions with trees.
// Compile with c++ -O3 -std=c++17. Assertions must stay enabled.
// With --records, print the records to stdout after checking them.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Enable assertions.
#endif

using namespace std;
using Mask = __uint128_t;
using Paths = vector<pair<int,int>>;

// L=0, x=1, y=2, R=3 are the four exposed connections of a strip.
// Active ends of paths at the markers use 4 and 5. A strip with
// one open tree has root connection d=6. Other numbers label joints.
// Patches use just L,x,R, with x the stem.
struct Network {
    int degree[20]{};
    int parent[20];

    Network() {
        for (int i=0; i<20; ++i) parent[i]=i;
    }
    int root(int v) {
        while (parent[v]!=v) v=parent[v];
        return v;
    }
    void edge(int a, int b) {
        ++degree[a];
        ++degree[b];
        parent[root(a)]=root(b);
    }
    void insert(const Paths& p, array<int,7> lab) {
        for (auto [a,b]:p) edge(lab[a],lab[b]);
    }
    Paths read() {
        vector<int> ends[20];
        for (int i=0; i<20; ++i) {
            if (!degree[i]) continue;
            if (degree[i]!=(i<7 ? 1 : 2)) return {};
            if (i<7) ends[root(i)].push_back(i);
        }
        Paths p;
        for (int i=0; i<20; ++i) if (degree[i] && root(i)==i) {
            // A component with no exit is a cycle.
            if (ends[i].size()!=2) return {};
            p.emplace_back(ends[i][0],ends[i][1]);
        }
        sort(p.begin(),p.end());
        if (degree[5]) {
            assert(degree[4]);
            if (find(p.begin(),p.end(),make_pair(4,5))!=p.end()) {
                if (p.size()>1) return {};
            } else {
                // Terminal names are interchangeable.
                int term=4;
                for (auto& ab:p) for (int* t:{&ab.first,&ab.second})
                    if (*t==4 || *t==5) *t=term++;
                assert(term==6);
            }
        }
        return p;
    }
};

struct Entry {
    Paths paths;
    int ends=0;
};

map<Paths,int> ids;
array<Entry,128> entries;

Mask code(Network net) {
    auto p=net.read();
    if (p.empty()) return 0;
    if (!ids.count(p)) {
        int i=int(ids.size());
        assert(i<128);
        ids.emplace(p,i);
        entries[i]={p,net.degree[4]+net.degree[5]};
    }
    return Mask(1)<<ids.at(p);
}

const string alphabet="LURlurab";
const array<Paths,8> visits={
    Paths{{1,3}}, Paths{{0,3}}, Paths{{0,1}},
    Paths{{0,4}}, Paths{{1,4}}, Paths{{3,4}},
    Paths{{0,4},{1,3}}, Paths{{0,1},{3,4}}
};

enum { P,W,E,F,X,Y,Z };
const vector<string> words[]={
    {"LUR"}, {"LU","LR","UR"}, {"ura","lub","lrab"},
    {"lu","ur","ua","ra","lb","ub","ab"},
    {"URura","LRlrab","LUluab"},
    {"Rluab","URurab","Ulrab","LRlrab","Lurab","LUluab","LURuab"},
    {"lu","ur","ua","ra","lb","ub","ab"}
};

using Edges=array<pair<int,int>,3>;
Edges pairsAt(int a,int b,int c) {
    return {make_pair(a,b),make_pair(b,c),make_pair(c,a)};
}
Mask column(const string& w) {
    Mask result=0;
    for (char ch:w) for (auto [a,b]:pairsAt(1,2,7)) {
        Network net;
        net.insert(visits.at(alphabet.find(ch)), {0,7,2,3,4,5});
        net.edge(a,b);
        result |= code(net);
    }
    return result;
}

int low(Mask m) {
    return uint64_t(m) ? __builtin_ctzll(uint64_t(m))
                       : 64+__builtin_ctzll(uint64_t(m>>64));
}

Mask concatenate(Mask a, Mask b, int capacity,bool open=false) {
    static Mask cache[2][2][128][128]{};
    static bool known[2][2][128][128]{};
    Mask result=0;
    for (Mask u=a; u; u&=u-1) for (Mask v=b; v; v&=v-1) {
        int i=low(u),j=low(v);
        Mask& c=cache[open][capacity-1][i][j];
        if (!known[open][capacity-1][i][j]) {
            known[open][capacity-1][i][j]=true;
            int n=entries[i].ends;
            if (n+entries[j].ends<=capacity) {
                Network net;
                net.insert(entries[i].paths,{0,1,7,8,4,5,9});
                net.insert(entries[j].paths,{8,7,2,3,4+n,5+n,10});
                if (open) {
                    for (auto [t,z]:pairsAt(9,10,6)) {
                        Network alt=net;
                        alt.edge(t,z);
                        c|=code(alt);
                    }
                } else c=code(net);
            }
        }
        result |= c;
    }
    return result;
}

// A bare leaf has an optional wire across its empty top interval.
Mask topLeaf() {
    Mask r=0;
    for (auto [t,z]:pairsAt(1,2,6)) {
        Network a;
        a.edge(t,z);
        r|=code(a);
        a.edge(0,3);
        r|=code(a);
    }
    return r;
}

// Append one leaf on the right, or close an open tree on the left.
// The old bottom connection joined to the new vertex is named 7.
// On closing, the old root is joined at 8. Otherwise 6 is a new port.
Mask unary(Mask m,bool close) {
    Mask v=0;
    for (; m; m&=m-1) {
        int i=low(m);
        for (auto [t,z]:pairsAt(close ? 1 : 2,7,close ? 8 : 6)) {
            Network a;
            if (close) a.insert(entries[i].paths,{0,7,2,3,4,5,8});
            else a.insert(entries[i].paths,{0,1,7,3,4,5,8});
            a.edge(t,z);
            v|=code(a);
        }
    }
    return v;
}

bool rootedOK(Mask m,int k) {
    string possible;
    for (; m; m&=m-1) for (auto [a,b]:pairsAt(7,8,1)) {
        Network net;
        net.insert(entries[low(m)].paths,{0,7,8,3,4,5});
        net.edge(a,b);
        auto result=net.read();
        for (int j=0; j<8; ++j)
            if (visits[j]==result) possible.push_back(alphabet[j]);
    }
    for (const auto& w:words[k])
        if (w.find_first_not_of(possible)==string::npos) return true;
    return false;
}

bool circleOK(Mask m) {
    for (const auto& w:words[X]) {
        bool success=false;
        for (Mask t=concatenate(m,column(w),2); t; t&=t-1) {
            Network net;
            net.insert(entries[low(t)].paths,{7,8,8,7,4,5});
            if (net.read()==Paths{{4,5}}) success=true;
        }
        if (!success) return false;
    }
    return true;
}

int combined(int a,int b,bool central) {
    if (central) return a+b<=4 ? a+b : -1;
    if (a>b) swap(a,b);
    if (a==P) return b;
    if (a==W && b==E) return F;
    if (a==X && b==X) return Y;
    if (a==X && b==Y) return Z;
    return -1;
}



struct Key {
    int kind, form, arms;
    bool operator<(const Key& r) const {
        return tie(kind,form,arms)<tie(r.kind,r.form,r.arms);
    }
};

// Forms 1, 2, 3 are finished strips of length 1, even, odd >=3.
// Form 4 is a bare leaf. 5+2*a+b encodes an open strip with
// distance parities a,b (left and right) to the open root.
int leftBit(int i)  { return i==4 ? 0 : (i-5)/2; }
int rightBit(int i) { return i==4 ? 0 : (i-5)%2; }
int openForm(int a,int b) { return 5+2*a+b; }

struct Item {
    Key key;
    Mask states;
};
struct Row {
    vector<Mask> sets;
    vector<size_t> serial;
    // Trying the last successful witness first does not change the test.
    Mask last=0;
    bool covers(Mask s) {
        assert(s);
        if (last && (last&s)==last) return true;
        for (auto r:sets) if ((r&s)==r) {
            last=r;
            return true;
        }
        return false;
    }
    void reduce(Mask s, size_t t) {
        size_t n=0;
        for (size_t j=0; j<sets.size(); ++j) if ((sets[j]&s)!=s) {
            sets[n]=sets[j];
            serial[n++]=serial[j];
        }
        sets.resize(n);
        serial.resize(n);
        sets.push_back(s);
        serial.push_back(t);
        last=s;
    }
};

// Fixing one factor saves repeated evaluations of elementary joins.
// The operation distributes over unions, in either order of its arguments.
struct Product {
    bool flip, open;
    int cap;
    Mask fixed, single[128]{}, seen=0;
    Product(Mask s, bool f, bool o, int c):flip(f),open(o),cap(c),fixed(s) {}
    Mask operator()(Mask t) {
        Mask result=0;
        for (; t; t&=t-1) {
            int i=low(t);
            Mask b=Mask(1)<<i;
            if (!(seen&b)) {
                single[i]=flip ? concatenate(b,fixed,cap,open)
                               : concatenate(fixed,b,cap,open);
                seen|=b;
            }
            result|=single[i];
        }
        return result;
    }
};

struct Census {
    bool central;
    map<Key,Row> rows;
    vector<Item> work;
    explicit Census(bool c):central(c) {}

    void offer(Key key,Mask s) {
        auto& out=rows[key];
        if (!out.covers(s)) {
            out.reduce(s,work.size());
            work.push_back({key,s});
        }
    }

    int initialize(bool replay) {
        int total=0;
        auto start=[&](Key key, Mask m) {
            if (replay) assert(rows.at(key).covers(m));
            else offer(key,m);
            ++total;
        };
        for (int k=0; k<(central ? 2 : 7); ++k)
            for (auto& word:words[central && k==1 ? X : k])
                start({k,1,1},column(word));
        start({0,4,0},topLeaf());
        return total;
    }

    void run() {
        int cap=central ? 2 : 1;
        initialize(false);
        for (size_t t=0; t<work.size(); ++t) {
            auto [key,s]=work[t];
            const auto& here=rows.at(key).serial;
            if (!binary_search(here.begin(),here.end(),t)) continue;
            auto [p,i,h]=key;
            if (i<4)
                offer({p,openForm(i%2,0),h},unary(s,false));
            else if (i>4 && leftBit(i)==0)
                offer({p,2+rightBit(i),h},unary(s,true));
            for (bool flip:{false,true}) {
                Product multiply(s,flip,i>=4,cap);
                for (auto& [other,src]:rows) {
                    auto [q,j,g]=other;
                    if ((i<4)!=(j<4)) continue;
                    int k=combined(p,q,central);
                    if (k<0) continue;
                    int l=flip ? j : i, r=flip ? i : j;
                    if (l>=4 && rightBit(l)==leftBit(r)) continue;
                    int form=l<4 ? 2+(l+r)%2 : openForm(1-leftBit(l),1-rightBit(r));
                    Key target{k,form,min(h+g,2)};
                    // New records are processed later. Copy only if
                    // offering the product can modify the source row.
                    size_t n=upper_bound(src.serial.begin(),src.serial.end(),t)-src.serial.begin();
                    if (!n) continue;
                    auto& out=rows[target];
                    vector<Mask> copy;
                    if (&out==&src)
                        copy.assign(src.sets.begin(),src.sets.begin()+n);
                    const auto& sets=copy.empty() ? src.sets : copy;
                    for (size_t j0=0; j0<n; ++j0) {
                        Mask s0=multiply(sets[j0]);
                        if (!out.covers(s0)) {
                            out.reduce(s0,work.size());
                            work.push_back({target,s0});
                        }
                    }
                }
            }
#ifdef VERBOSE
            if (t%2000==0) cerr << t << " / " << work.size() << endl;
#endif
        }
    }

    // Independent of the discovery order. Check every required
    // transition on *all* surviving pairs, without altering the sets.
    void verify() {
        long long base=initialize(true), singles=0, opens=0, joins=0, forks=0;
        long long append=0, enclose=0, finish=0;
        for (auto& [k,r]:rows) {
            r.last=0;
            if (k.form<4) singles+=r.sets.size();
            else opens+=r.sets.size();
        }
        for (auto& [key,row]:rows) for (Mask s:row.sets) {
            assert(s);
            auto [p,i,h]=key;
            if (i<4) {
                assert(rows.at({p,openForm(i%2,0),h}).covers(unary(s,false)));
                ++append;
                if (i==3 && h==2 && (!central || p==4)) {
                    assert(central ? circleOK(s) : rootedOK(s,p));
                    ++finish;
                }
            } else if (i>4 && !leftBit(i)) {
                assert(rows.at({p,2+rightBit(i),h}).covers(unary(s,true)));
                ++enclose;
            }
            Product combine(s,false,i>=4,central ? 2 : 1);
            for (auto& [other,src]:rows) {
                auto [q,j,g]=other;
                int k=combined(p,q,central);
                if (k<0 || (i<4)!=(j<4)) continue;
                if (i>=4 && rightBit(i)==leftBit(j)) continue;
                int f=i<4 ? 2+(i+j)%2 : openForm(1-leftBit(i),1-rightBit(j));
                if (i<4) joins+=src.sets.size();
                else forks+=src.sets.size();
                auto& out=rows.at({k,f,min(h+g,2)});
                for (Mask t:src.sets) assert(out.covers(combine(t)));
            }
        }
        cerr << (central ? "central" : "rooted") << " initial " << base
             << " finished " << singles << " open " << opens
             << " concat " << joins << " forks " << forks
             << " append " << append << " enclose " << enclose
             << " closures " << finish << endl;
    }

    void dump() const {
        // Each line is one record. Connections are L,x,y,R,e,f,d.
        for (const auto& [key,row]:rows) for (Mask s:row.sets) {
            cout << int(central) << ' ' << key.kind << ' ' << key.form << ' ' << key.arms;
            for (;s;s&=s-1) {
                cout << ' ';
                for (auto [a,b]:entries[low(s)].paths)
                    cout << "LxyRefd"[a] << "LxyRefd"[b];
            }
            cout << '\n';
        }
    }
};
int main(int argc,char** argv) {
    bool output=argc==2 && string(argv[1])=="--records";
    assert(argc==1 || output);
    for (bool c:{false,true}) {
        Census table(c);
        table.run();
        table.verify();
        if (output) table.dump();
    }
}
