// An independent check of the five-connected forest case.
// Build with a C++17 compiler and run without arguments. No files are read.
//
// A bit in a Table represents one matching of numbered boundary edges.
// The transfer calculation uses disjoint sets on ports. The geometry
// calculation starts over with vertices and triangles and computes the
// possible omissions by two-coloring the vertices of the actual disk.

#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using std::array;
using std::map;
using std::pair;
using std::set;
using std::string;
using std::vector;
using Mask = std::uint64_t;
using Table = Mask;
using Pair = pair<int,int>;
using Matching = vector<Pair>;

void require(bool p, const char* message) {
    if (!p) throw std::runtime_error(message);
}
Mask bit(int i) {
    require(0 <= i && i < 64, "bit index out of bounds");
    return Mask(1) << i;
}
int first(Mask m) { return __builtin_ctzll(m); }
int size(Mask m) { return __builtin_popcountll(m); }
Pair edge(int a, int b) { return std::minmax(a,b); }
bool subset(Mask a, Mask b) { return (a & b) == a; }

// Keep only inclusion-minimal elements, whether tables or sets of omissions.
bool insertMinimal(vector<Mask>& xs, Mask v) {
    for (Mask x : xs) if (subset(x,v)) return false;
    xs.erase(std::remove_if(xs.begin(), xs.end(), [v](Mask x) {
        return subset(v,x);
    }), xs.end());
    xs.push_back(v);
    return true;
}
bool dominates(Mask x, const vector<Mask>& lower) {
    for (Mask v : lower) if (subset(v,x)) return true;
    return false;
}

struct Components {
    vector<int> parent;
    explicit Components(int n) : parent(n, -1) {}
    int find(int x) const {
        while (parent[x] >= 0) x = parent[x];
        return x;
    }
    bool unite(int x, int y) {
        x = find(x);
        y = find(y);
        if (x == y) return false;
        if (parent[x] > parent[y]) std::swap(x,y);
        parent[x] += parent[y];
        parent[y] = x;
        return true;
    }
};

// Generate the noncrossing partial matchings, including the empty one.
vector<Matching> noncrossing(const vector<int>& rim) {
    if (rim.empty()) return { Matching{} };
    vector<Matching> result = noncrossing({rim.begin()+1, rim.end()});
    for (int j=1; j<int(rim.size()); ++j) {
        auto a = noncrossing({rim.begin()+1, rim.begin()+j});
        auto b = noncrossing({rim.begin()+j+1, rim.end()});
        for (const auto& m : a) for (const auto& n : b) {
            Matching merged = m;
            merged.insert(merged.end(), n.begin(), n.end());
            merged.push_back(edge(rim[0], rim[j]));
            std::sort(merged.begin(),merged.end());
            result.push_back(merged);
        }
    }
    std::sort(result.begin(),result.end());
    return result;
}

struct Basis {
    vector<Matching> words;
    map<Matching, Table> index;
    Table full;
    explicit Basis(vector<int> rim) : words(noncrossing(rim)) {
        for (int i=0; i<int(words.size()); ++i) index[words[i]] = bit(i);
        require(index.size() == words.size() && words[0].empty(), "bad basis");
        full = bit(int(words.size()))-2;
    }
    Table encode(Matching m) const {
        std::sort(m.begin(),m.end());
        return index.at(m);
    }
};

const Basis wire({0,1}), tri({0,1,2}), quad({0,2,3,1}),
            pent({0,2,4,3,1}), cap({4,0,1,3,2}), hex({0,1,2,5,4,3});

struct Piece {
    string ports;
    const Basis& basis;
    Table table;
};

// Glue whole profiles by identifying each pair of like labels. Unused
// labels have degree zero. Every component must be an open path.
Table glue(const Basis& output, const string& exterior, const vector<Piece>& pieces) {
    map<char,int> node;
    auto add = [&](char c) {
        int k = int(node.size());
        node.emplace(c,k);
    };
    for (char c : exterior) add(c);
    for (const auto& f : pieces) for (char c : f.ports) add(c);
    int n = int(node.size()), out = int(exterior.size());
    vector<int> occurrences(n);
    for (const auto& f : pieces) for (char c : f.ports) ++occurrences[node[c]];
    for (int i=0; i<n; ++i)
        require(occurrences[i] == (i<out ? 1 : 2), "wrong port multiplicity");

    Table result = 0;
    auto visit = [&](auto&& rec, int pos, Components c, vector<int> degrees) -> void {
        if (pos == int(pieces.size())) {
            for (int i=out; i<n; ++i) if (degrees[i]==1) return;
            Matching m;
            for (int i=0; i<out; ++i) if (degrees[i])
                for (int j=i+1; j<out; ++j) if (c.find(i)==c.find(j))
                    m.emplace_back(i,j);
            result |= output.encode(m);
            return;
        }
        const auto& f = pieces[pos];
        for (Mask s=f.table; s; s&=s-1) {
            Components next = c;
            auto d = degrees;
            bool ok = true;
            for (Pair e : f.basis.words[first(s)]) {
                int u=node.at(f.ports[e.first]), v=node.at(f.ports[e.second]);
                if (!next.unite(u,v)) { ok=false; break; }
                ++d[u];
                ++d[v];
            }
            if (ok) rec(rec,pos+1,next,d);
        }
    };
    visit(visit,0,Components(n),vector<int>(n));
    return result;
}

Piece triangle(string ports) { return {ports,tri,tri.full}; }
Piece line(string ports) { return {ports,wire,wire.full|1}; }
Piece row(string ports, Table m) { return {ports,hex,m}; }

// Precompute singleton joins and their extensions to bytes of a table.
class Transfer {
    using Bytes = array<array<Table,256>,7>;
    vector<Bytes> action;
    array<Table,51> atRoot{}, atParent{}, atCap{};
    Table apply(const array<Table,51>& f, Table t) const {
        Table output=0;
        for (; t; t&=t-1) output |= f[first(t)];
        return output;
    }
public:
    Table I, P, J, wide;
    Transfer() : action(51) {
        require(size(pent.full)==20 && size(hex.full)==50, "matching counts");
        Table x0=glue(quad,"ABCD",{line("AB"),line("CD")});
        Table x1=glue(quad,"ABCD",{triangle("ABz"),triangle("CDz")});
        Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
        require(size(x0)==4 && size(x1)==5 && size(leaf)==6, "base profiles");
        auto station = [](Table y) {
            return glue(hex,"ABCDEF",{{"ADBEx",pent,y},triangle("xCF")});
        };
        J=station(leaf);
        wide=station(pent.full);
        I=glue(hex,"ABCDEF",{line("AD"),line("BE"),line("CF")});
        P=glue(hex,"ABCDEF",{{"ADBE",quad,x1},line("CF")});

        for (Table a : {x0,x1}) {
            require(glue(quad,"ABCD",{{"AULV",quad,a},{"UBVDR",pent,pent.full},
                                       triangle("LRC")})==quad.full,"marked opening");
            for (Table l : {leaf,pent.full}) for (Table r : {leaf,pent.full}) {
                if (l==leaf && r==leaf) continue;
                require(glue(pent,"ABCDH",{{"AUCVr",pent,l},{"UuVv",quad,a},
                                             {"uBvDs",pent,r},triangle("rsH")})
                        ==pent.full, "red triangle");
            }
        }

        for (int i=0; i<51; ++i) {
            Table m=bit(i);
            atRoot[i]=glue(pent,"ABCDE",{row("ACuBDv",m),triangle("uvE")});
            atParent[i]=glue(hex,"ABCDEF",{row("ABuDEv",m),triangle("uCt"),
                                            triangle("vFt")});
            atCap[i]=glue(cap,"ABCDE",{row("pABqCD",m),triangle("pqE")});
            for (int j=0; j<51; ++j) {
                Table x=glue(hex,"ABCDEF",{row("ABCxyz",m),row("xyzDEF",bit(j))});
                action[i][j/8][bit(j%8)] = x;
            }
            for (auto& chunk : action[i]) for (int k=1; k<256; ++k)
                if (k & (k-1)) chunk[k]=chunk[k&(k-1)] | chunk[k&-k];
        }
        for (int j=0; j<51; ++j)
            require(product(I,bit(j))==bit(j) && product(bit(j),I)==bit(j), "identity");

        for (Table t : {product(P,J),product(J,P)})
            require(power(t,3)==power(t,6), "protected length identity");
        require(product(J,power(product(P,J),2))==product(J,power(product(P,J),5)),
                "leaf periodicity");
    }
    Table product(Table l, Table r) const {
        Table out=0;
        for (; l; l&=l-1) {
            const Bytes& a=action[first(l)];
            for (int i=0; i<7; ++i) out |= a[i][(r>>(8*i))&255];
        }
        return out;
    }
    Table power(Table t, int n) const {
        Table r=I;
        for (int i=0; i<n; ++i) r=product(r,t);
        return r;
    }
    Table close(Table m) const { return apply(atRoot,m); }
    Table bridge(Table m) const { return apply(atParent,m); }
    bool openPath(Table m) const {
        for (Mask t=apply(atCap,m); t; t&=t-1)
            if (cap.words[first(t)].size()==1) return true;
        return false;
    }
};

// A layer has k leaves on the left and l on the right. Fields i,j say
// whether a P column touches the child. The sentinel i=-1 describes a
// final, pure layer with k successive leaves.
struct Layer {
    int k, i, l, j;
    bool pure() const { return i<0; }
    bool operator<(const Layer& t) const {
        return std::tie(k,i,l,j)<std::tie(t.k,t.i,t.l,t.j);
    }
};
Layer pure(int n) { return {n,-1,0,0}; }
using Chain = vector<Layer>;

struct Face {
    array<int,3> vertices;
    int number;                  // -1 for a protected triangle
    array<int,3> edges{};
};
struct Side {
    int a,b;
    vector<int> faces;
};
struct Disk {
    int sites=0, ordinary=0;
    vector<Face> faces;
    vector<Side> sides;
    map<Pair,int> sideIndex;
    vector<int> outside, inside;
    set<int> boundary, unknown;
    vector<Mask> neighbors;
    int site() { return sites++; }
    int side(int a,int b) {
        Pair e=edge(a,b);
        auto [it,fresh] = sideIndex.emplace(e,int(sides.size()));
        if (fresh) sides.push_back({e.first,e.second,{}});
        return it->second;
    }
    void add(int a,int b,int c,bool locked=false) {
        if (locked) for (int v : {a,b,c}) unknown.insert(v);
        Face f{{a,b,c},locked ? -1 : ordinary++};
        f.edges = {side(a,b),side(b,c),side(c,a)};
        for (int e : f.edges) sides[e].faces.push_back(int(faces.size()));
        faces.push_back(f);
    }

    explicit Disk(const Chain& shape, bool root=true, bool unclosed=false) {
        // Create a fresh red or green site on each advance, sharing the
        // current one across a zero-width column. This list of triangles
        // has no reference to a matching transfer.
        require(!unclosed || (root && shape.size()==1 && shape[0].pure()), "open strip");
        int p=site(), a=site(), y=site(), h=root ? -1 : site(), center=-1;
        int g=a, r=y;
        auto hexagon = [&](int b,int z,int u) {
            return vector<int>{side(p,b),side(b,z),side(z,u),
                               side(p,g),side(g,r),side(r,u)};
        };
        auto build = [&](auto&& rec,int pos,int parent) -> void {
            int x=site(), start=r;
            if (pos==0) center=x;
            Layer c=shape.at(pos);
            auto leaf = [&](bool lock) {
                int t=site();
                add(x,r,t,lock);
                add(g,r,t,lock);
                r=t;
            };
            auto column = [&](bool lock) {
                int t=site();
                add(r,g,t,lock);
                add(p,g,t,lock);
                g=t;
            };
            if (c.pure()) {
                require(pos+1==int(shape.size()), "early pure layer");
                for (int j=0; j<c.k; ++j) {
                    bool lock=c.k>=(unclosed ? 9 : 10) && 4<=j && j<=6;
                    if (j) column(lock);
                    leaf(lock);
                }
            } else {
                for (int j=0; j<c.k; ++j) {
                    bool lock=c.k>=6 && 1<=j && j<=3;
                    leaf(lock);
                    if (j+1<c.k || c.i) column(lock);
                }
                if (pos+1<int(shape.size())) rec(rec,pos+1,x);
                else {
                    int b=g, z=r;
                    g=site();
                    r=site();
                    inside=hexagon(b,z,x);
                    for (int v : {p,b,z,x,r,g}) unknown.insert(v);
                }
                for (int j=c.l-1; j>=0; --j) {
                    bool lock=c.l>=6 && 1<=j && j<=3;
                    if (j+1<c.l || c.j) column(lock);
                    leaf(lock);
                }
            }
            if (unclosed) return;
            if (parent<0) add(x,start,r);
            else {
                add(parent,x,start);
                add(parent,x,r);
            }
        };
        build(build,0,h);
        if (unclosed) outside=hexagon(a,y,center);
        else if (root) outside={side(p,a),side(p,g),side(a,y),side(g,r),side(y,r)};
        else outside=hexagon(a,y,h);
        for (int e : outside) {
            boundary.insert(sides[e].a);
            boundary.insert(sides[e].b);
        }
        require(boundary.size()==outside.size(), "repeated boundary site");
        require(ordinary<=64, "omission set too large");
        require(sites-int(sides.size())+int(faces.size())+(!inside.empty())==1,
                "disk Euler relation");
        neighbors.assign(ordinary,0);
        vector<int> count(sides.size());
        for (int e : outside) ++count[e];
        for (int e : inside) ++count[e];
        for (int e=0; e<int(sides.size()); ++e) {
            const auto& fs=sides[e].faces;
            require(count[e]+fs.size()==2, "disk edge incidence");
            if (fs.size()!=2) continue;
            int u=faces[fs[0]].number, v=faces[fs[1]].number;
            if (u<0 || v<0) continue;
            neighbors[u] |= bit(v);
            neighbors[v] |= bit(u);
        }
    }
};

// A coloring fixes which edges are crossed. Each nonmonochromatic
// triangle joins its two crossed sides. Each monochromatic triangle is
// an omission. The remaining hole, if present, has its own profile.
// Conversely, every such collection of visits gives these colors up to
// complement. Indeed a primal facial walk uses an even number of crossed
// edges, including at the six-sided hole filled in as one abstract face.
using Alternatives = map<Table, vector<Mask>>;
struct Coloring {
    const Disk& d;
    map<Mask,set<Matching>> signatures;
    map<Mask,array<Table,51>> responses;

    explicit Coloring(const Disk& disk,int limit) : d(disk) {
        vector<int> order{0}, rank(d.sites,-1);
        rank[0]=0;
        // Prefer a site that completes triangles so that infeasible
        // assignments can be stopped near the root of the search.
        while (int(order.size())<d.sites) {
            vector<int> score(d.sites);
            for (const auto& f : d.faces) {
                int n=0;
                for (int v : f.vertices) n+=(rank[v]>=0);
                for (int v : f.vertices) score[v]+= (n==2 ? 10000 : n==1 ? 100 : 1);
            }
            int pick=-1;
            for (int v=0; v<d.sites; ++v)
                if (rank[v]<0 && (pick<0 || score[v]>score[pick])) pick=v;
            rank[pick]=int(order.size());
            order.push_back(pick);
        }
        vector<vector<int>> finished(d.sites);
        for (int j=0; j<int(d.faces.size()); ++j) {
            auto v=d.faces[j].vertices;
            finished[std::max({rank[v[0]],rank[v[1]],rank[v[2]]})].push_back(j);
        }
        vector<int> color(d.sites);

        // Exact states at a few cuts keep long strips small. A processed
        // triangle has every vertex assigned. The unprocessed triangles
        // need only their incident colors, the identity of omissions and
        // the pairing of crossed sides on the cut, including exterior
        // contacts. Retain both end colors of any wire shared directly
        // by the exterior and the hole.
        struct Cut {
            vector<int> cells, ports, sites;
            set<std::tuple<Mask,vector<int>,Matching>> seen;
        };
        map<int,Cut> cuts;
        for (int k=10; k+2<d.sites; k+=5) {
            Cut& cut=cuts[k];
            vector<int> degree(d.sides.size());
            set<int> needed;
            for (int j=0; j<int(d.faces.size()); ++j) {
                const Face& f=d.faces[j];
                auto v=f.vertices;
                if (std::max({rank[v[0]],rank[v[1]],rank[v[2]]})<k) {
                    cut.cells.push_back(j);
                    for (int e : f.edges) ++degree[e];
                } else for (int u : v) needed.insert(u);
            }
            for (int e=0; e<int(d.sides.size()); ++e) {
                if (degree[e]==1) cut.ports.push_back(e);
                if (d.sides[e].faces.empty()) {
                    needed.insert(d.sides[e].a);
                    needed.insert(d.sides[e].b);
                }
            }
            for (int u : needed) if (rank[u]<k) cut.sites.push_back(u);
        }
        auto search = [&](auto&& rec,int k, Mask omitted) -> void {
            if (k==d.sites) {
                vector<int> ports=d.outside;
                ports.insert(ports.end(),d.inside.begin(),d.inside.end());
                Matching m;
                if (trace(color,nullptr,ports,m)) signatures[omitted].insert(m);
                return;
            }
            auto where=cuts.find(k);
            if (where!=cuts.end()) {
                Cut& cut=where->second;
                Matching m;
                if (!trace(color,&cut.cells,cut.ports,m)) return;
                vector<int> values;
                for (int u : cut.sites) values.push_back(color[u]);
                if (!cut.seen.emplace(omitted,values,m).second) return;
            }
            for (int c : {0,1}) {
                color[order[k]]=c;
                Mask m=omitted;
                bool ok=true;
                for (int j : finished[k]) {
                    const auto& f=d.faces[j];
                    const auto& v=f.vertices;
                    if (color[v[0]]!=color[v[1]] || color[v[1]]!=color[v[2]]) continue;
                    if (f.number<0 || size(m)==limit || (d.neighbors[f.number]&m)) {
                        ok=false;
                        break;
                    }
                    m |= bit(f.number);
                }
                if (ok) rec(rec,k+1,m);
            }
        };
        // The initial vertex has color zero throughout.
        search(search,1,0);
        for (const auto& [omitted,paths] : signatures) {
            auto& row=responses[omitted];
            for (const auto& m : paths) {
                if (d.inside.empty()) row[0] |= complete(m,{});
                else for (int i=1; i<51; ++i) row[i] |= complete(m,hex.words[i]);
            }
        }
    }

    bool trace(const vector<int>& color, const vector<int>* cells,
               const vector<int>& ports, Matching& m) const {
        Components components(int(d.sides.size()));
        auto crossed=[&](int e) {
            return color[d.sides[e].a]!=color[d.sides[e].b];
        };
        int n=cells ? int(cells->size()) : int(d.faces.size());
        for (int i=0; i<n; ++i) {
            const Face& f=d.faces[cells ? (*cells)[i] : i];
            int last=-1;
            for (int e : f.edges) if (crossed(e)) {
                if (last>=0 && !components.unite(last,e)) return false;  // closed component
                last=e;
            }
        }
        // A single primal edge can serve as both an outer and a hole
        // contact. Its two occurrences give the zero-cell wire.
        int count=0;
        for (int i=0; i<int(ports.size()); ++i) if (crossed(ports[i])) {
            ++count;
            for (int j=0; j<i; ++j)
                if (components.find(ports[j])==components.find(ports[i]))
                    m.emplace_back(j,i);
        }
        require(2*int(m.size())==count,"open components");
        return true;
    }

    Table complete(const Matching& outer, const Matching& innermost) const {
        int n=int(d.outside.size());
        Components c(n+int(d.inside.size()));
        Mask active=0;
        for (Pair e : outer) {
            active |= bit(e.first)|bit(e.second);
            c.unite(e.first,e.second);
        }
        Mask filled=0;
        for (Pair e : innermost) {
            filled |= bit(e.first)|bit(e.second);
            if (!c.unite(n+e.first,n+e.second)) return 0;
        }
        if ((active>>n)!=filled) return 0;
        Matching answer;
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j)
            if (c.find(i)==c.find(j)) answer.emplace_back(j,i);
        return (n==5 ? pent : hex).encode(answer);
    }

    Alternatives options(Table hidden=1) const {
        Alternatives answer;
        for (const auto& [m,outputs] : responses) {
            Table a=0;
            for (Mask t=hidden; t; t&=t-1) a|=outputs[first(t)];
            for (; a; a&=a-1) insertMinimal(answer[a&-a],m);
        }
        return answer;
    }
};

// Necessary angular conditions. An oriented edge points at the end
// where the sum of the two angles is at least pi. Test feasibility
// only. No accepted orientation is assumed geometrically realizable.
class Charges {
    struct Arrow {
        int end[2];
        Mask incident;
    };
    struct Site {
        bool rim=false;
        int limit=0;
        int out=0;
        int in=0;
        Mask previous=0;
    };
    const Disk& d;
    vector<Arrow> sides;
    vector<Site> sites;
    map<Mask,bool> known;
    int receivers, allowance;

    bool possible(const Arrow& e, int head) const {
        const Site& to=sites[e.end[head]];
        const Site& from=sites[e.end[1-head]];
        if (from.out==from.limit || to.in==2) return false;
        if (to.in==1 && !(to.previous&e.incident)) return false;
        return to.in || !to.rim || receivers<allowance;
    }

    bool assign(vector<int>& todo, int k) {
        if (!k) return true;
        int pick=0, number=3;
        for (int i=0; i<k; ++i) {
            auto& e=sides[todo[i]];
            int n=int(possible(e,0))+int(possible(e,1));
            if (!n) return false;
            if (n<number) { pick=i; number=n; }
        }
        std::swap(todo[pick],todo[k-1]);
        const Arrow& e=sides[todo[k-1]];
        for (int j : {0,1}) if (possible(e,j)) {
            Site& v=sites[e.end[j]];
            Site& u=sites[e.end[1-j]];
            bool newRim=v.rim && v.in==0;
            receivers+=newRim;
            Mask before=v.previous;
            v.previous=e.incident;
            ++v.in;
            ++u.out;
            bool yes=assign(todo,k-1);
            --u.out;
            --v.in;
            v.previous=before;
            receivers-=newRim;
            if (yes) return true;
        }
        return false;
    }

public:
    explicit Charges(const Disk& disk) : d(disk), sites(d.sites), receivers(0),
                                          allowance(int(d.boundary.size())-3) {
        vector<int> count(d.sites);
        for (const auto& f : d.faces) for (int v : f.vertices) ++count[v];
        for (int v=0; v<d.sites; ++v) {
            Site& p=sites[v];
            p.rim=d.boundary.count(v);
            if (p.rim || d.unknown.count(v)) p.limit=int(d.sides.size());
            else {
                require(count[v]>=5,"low degree in a complete link");
                p.limit=count[v]-3;
            }
        }
        for (const auto& s : d.sides) if (s.faces.size()==2) {
            int x=d.faces[s.faces[0]].number, y=d.faces[s.faces[1]].number;
            if (x>=0 && y>=0) sides.push_back({{s.a,s.b},bit(x)|bit(y)});
        }
    }

    bool canBlock(Mask unavailable) {
        auto [it,fresh] = known.emplace(unavailable,false);
        if (fresh) {
            vector<int> todo;
            for (int i=0; i<int(sides.size()); ++i)
                if (sides[i].incident&unavailable) todo.push_back(i);
            it->second=assign(todo,int(todo.size()));
        }
        return it->second;
    }

    // To make every candidate fail, at least one triangle in each set
    // of omissions must have all its available donor sides blocked.
    vector<Mask> hitting(const vector<Mask>& options) {
        vector<Mask> hits;
        set<Mask> seen;
        Mask forced=0;
        for (Mask m : options) {
            if (!m) return {};
            if (size(m)==1) forced |= m;
        }
        auto search=[&](auto&& rec, Mask h) -> void {
            if (!seen.insert(h).second || dominates(h,hits) || !canBlock(h)) return;
            for (Mask m : options) if ((m&h)==0) {
                for (; m; m&=m-1) rec(rec,h|(m&-m));
                return;
            }
            insertMinimal(hits,h);
        };
        search(search,forced);
        return hits;
    }

    vector<Table> lowerBounds(Alternatives choices, Table goal) {
        // If several requests fail, the union of one hit per failed
        // request must be orientable too. Also retain the option to
        // skip each request, since its success is compatible with a
        // different obstruction elsewhere.
        set<Mask> states{0};
        for (Mask t=goal; t; t&=t-1) {
            vector<Mask> hits=hitting(choices[t&-t]);
            if (hits.empty()) continue;
            set<Mask> extended=states;
            for (Mask h : hits) for (Mask f : states)
                if (canBlock(h|f)) extended.insert(h|f);
            states.swap(extended);
        }
        vector<Table> family;
        for (Mask h : states) {
            Table t=0;
            for (const auto& [word,opts] : choices)
                for (Mask m : opts) if (!(h&m)) t|=word;
            insertMinimal(family,t);
        }
        return family;
    }
};

struct SeedTables {
    array<vector<Table>,13> child;
    explicit SeedTables(const Transfer& ops) {
        std::cout<<"Pure ladders, number of minimal child tables\n";
        const int expected[]={0,0,0,24,11,8,6,2,2,2,6,4,1};
        for (int n=3; n<=12; ++n) {
            Table ladder=ops.product(ops.J,ops.power(ops.product(ops.P,ops.J),n-1));
            for (int root=0; root<=1; ++root) {
                if (root && n==3) continue;
                Disk disk({pure(n)},root);
                Coloring coloring(disk,2);
                auto options=coloring.options();
                Table raw=0;
                for (const auto& [w,choices] : options)
                    if (std::find(choices.begin(),choices.end(),0)!=choices.end())
                        raw|=w;
                require(raw==(root ? ops.close(ladder) : ops.bridge(ladder)),
                        "coloring and transfer disagree");
                Charges angular(disk);
                Table goal=(root ? pent : hex).full;
                auto lower=angular.lowerBounds(options,goal);
                if (root) require(lower==vector<Table>{goal},"deficient pure root");
                else {
                    std::cout<<"  n = "<<n<<"   size = "<<lower.size()<<std::endl;
                    require(int(lower.size())==expected[n],"unexpected pure table count");
                    child[n]=lower;
                }
            }
        }
    }
};

struct Exceptional {
    Table child;
    Layer context;
    Table requests;
};
struct Closure {
    vector<Table> all, minimum, safe;
    map<Table,set<int>> seedLengths;
    map<Table,vector<pair<Layer,Table>>> prior;
    set<Table> live;
    vector<Exceptional> failures;

    Closure(const Transfer& ops,const SeedTables& seeds) {
        set<Table> seen;
        auto add = [&](Table t) {
            if (seen.insert(t).second) all.push_back(t);
        };
        for (int n : {3,4}) for (Table t : seeds.child[n]) {
            seedLengths[t].insert(n);
            add(t);
        }
        Table side[6]={ops.I,ops.J};
        for (int k=2; k<=5; ++k)
            side[k]=ops.product(side[k-1],ops.product(ops.P,ops.J));

        // The left and right lengths 1 through 5 include every
        // possibility modulo the length-three period after length 2.
        int arcs=0;
        for (int s=0; s<int(all.size()); ++s) {
            Table input=all[s];
            for (int k=0; k<=5; ++k) for (int i=0; i<=int(k>0); ++i)
            for (int l=0; l<=5; ++l) for (int j=0; j<=int(l>0); ++j) {
                if (k+l==0) continue;
                Layer c{k,i,l,j};
                Table v=input;
                if (i) v=ops.product(ops.P,v);
                if (k) v=ops.product(side[k],v);
                if (j) v=ops.product(v,ops.P);
                if (l) v=ops.product(v,side[l]);
                Table u=ops.bridge(v);
                add(u);
                prior[u].emplace_back(c,input);
                ++arcs;
                Table missing=pent.full & ~ops.close(v);
                if (k+l>=2 && missing) {
                    failures.push_back({input,c,missing});
                    live.insert(input);
                }
            }
        }
        require(all.size()==825 && arcs==99000, "unary closure");
        require(failures.size()==540 && live.size()==212, "immediate exceptions");
        std::deque<Table> queue(live.begin(),live.end());
        while (!queue.empty()) {
            Table t=queue.front();
            queue.pop_front();
            for (const auto& p : prior[t])
                if (live.insert(p.second).second) queue.push_back(p.second);
        }
        require(live.size()==266,"predecessor closure");
        for (Table t : all) {
            insertMinimal(minimum,t);
            if (!live.count(t)) insertMinimal(safe,t);
            require(size(t)>=40,"small child table");
        }
        require(minimum.size()==229 && safe.size()==203,"lower bounds");
        for (int n=5; n<=12; ++n) for (Table t : seeds.child[n])
            require(dominates(t,safe),"long ladder lower bound");
        std::cout<<"Closure "<<all.size()<<", arcs "<<arcs
                 <<", exceptional contexts "<<failures.size()<<", live "<<live.size()
                 <<", minimal "<<minimum.size()<<", minimal safe "<<safe.size()<<std::endl;
    }
};

struct Prefix {
    bool leaf;
    int weight, special;
    Table t;
    int key() const { return (2*weight+int(leaf))*3+special; }
};

// Saturate independent buckets for the capped weight, last station
// and capped number of special stations. Recheck all transitions from
// the final minima. A change of worklist order has no effect on this
// final inclusion test.
struct Strips { vector<Table> low, high; };
Strips checkMixed(const Transfer& ops, const Closure& c) {
    Strips out;
    vector<Prefix> letters{{true,1,0,ops.J},{false,1,2,ops.wide}};
    for (Table t : c.minimum) letters.push_back({false,2,1,t});
    array<vector<Table>,30> rows;
    std::deque<Prefix> queue;
    auto add=[&](Prefix p) {
        if (insertMinimal(rows[p.key()],p.t)) queue.push_back(p);
    };
    auto successors=[&](Prefix p, auto emit) {
        for (int j : {0,1}) {
            Table start=j ? ops.product(p.t,ops.P) : p.t;
            for (const Prefix& next : letters) {
                if (!j && p.leaf && next.leaf) continue;
                emit(Prefix{next.leaf,std::min(4,p.weight+next.weight),
                            std::min(2,p.special+next.special),ops.product(start,next.t)});
            }
        }
    };
    for (Prefix p : letters) add(p);
    while (!queue.empty()) {
        Prefix p=queue.front();
        queue.pop_front();
        auto& row=rows[p.key()];
        if (std::find(row.begin(),row.end(),p.t)!=row.end()) successors(p,add);
    }

    int count=0, checked=0;
    auto verify=[&](Prefix p) {
        require(dominates(p.t,rows[p.key()]),"prefix not covered");
        ++checked;
    };
    for (Prefix p : letters) verify(p);
    for (int k=0; k<int(rows.size()); ++k) for (Table t : rows[k]) {
        Prefix p{bool((k/3)%2),k/6,k%3,t};
        successors(p,verify);
        ++count;
        if (p.special>=1 && p.weight>=3) insertMinimal(out.low,t);
        if (p.special>=1 && p.weight>=4) insertMinimal(out.high,t);
        if (p.special!=2) continue;
        if (p.weight>=3) require(dominates(ops.bridge(t),c.safe),"mixed child");
        if (p.weight>=4) require(ops.close(t)==pent.full,"mixed root");
    }
    std::cout<<"Minimal prefixes "<<count<<", initial and extension checks "
             <<checked<<std::endl;
    return out;
}

void checkOpen(const Transfer& ops, const Closure& c) {
    // The cap triangle gives a path if there is at least one single
    // pair on the five exterior contacts in their own cyclic order.
    int tests=0;
    vector<Table> ends=c.minimum;
    ends.push_back(ops.wide);
    for (int m=0; m<=5; ++m) {
        Table a=ops.power(ops.product(ops.P,ops.J),m);
        for (int n=0; n<=5; ++n) {
            if (m+n==0) continue;
            Table b=ops.power(ops.product(ops.J,ops.P),n);
            for (Table left : {ops.I,ops.P}) for (Table right : {ops.I,ops.P})
                for (Table middle : ends) {
                    Table t=ops.product(ops.product(a,left),ops.product(middle,right));
                    require(ops.openPath(ops.product(t,b)),"capped strip");
                    ++tests;
                }
        }
        if (m>0) {
            require(ops.openPath(ops.product(a,ops.P)),"isolated chordless strip");
            ++tests;
        }
    }
    require(tests==32205,"open band total");
    std::cout<<"Open bands "<<tests<<std::endl;
}

// Check all placements of a triangular opening, assuming the structural
// decomposition of the sphere. Every test here requires all three pairs.
// A full turn of the green rim uses the two contacts of the slit.
void checkOpenings(const Transfer& ops, Strips strips) {
    const int expected[]={0,0,0,21,22,28,33,34,34,31,33,34};
    std::cout<<"Pure unclosed strip sizes";
    for (int n=3; n<=11; ++n) {
        Disk disk({pure(n)},true,true);
        Coloring coloring(disk,1);
        Charges angular(disk);
        auto options=coloring.options();
        Table lower=0, raw=0;
        for (Table s=hex.full; s; s&=s-1) {
            Table word=s&-s;
            const auto& lists=options[word];
            if (std::find(lists.begin(),lists.end(),0)!=lists.end()) raw|=word;
            if (angular.hitting(lists).empty()) lower|=word;
        }
        Table m=ops.product(ops.J,ops.power(ops.product(ops.P,ops.J),n-1));
        require(raw==m, "open strip coloring and transfer disagree");
        std::cout<<' '<<size(lower);
        require(size(lower)==expected[n],"pure open strip size");
        insertMinimal(strips.low,lower);
        if (n>=4) insertMinimal(strips.high,lower);
    }
    std::cout<<std::endl;
    auto frame=[&](const vector<Table>& base) {
        vector<Table> minimal;
        for (Table t : base) for (Table l : {ops.I,ops.P}) for (Table r : {ops.I,ops.P})
            insertMinimal(minimal,ops.product(ops.product(l,t),r));
        return minimal;
    };
    auto low=frame(strips.low), high=frame(strips.high);
    std::cout<<"Minimal strips, unframed and framed, weight >= 3   "
             <<strips.low.size()<<' '<<low.size()<<"\n"
             <<"Minimal strips, unframed and framed, weight >= 4   "
             <<strips.high.size()<<' '<<high.size()<<std::endl;
    require(strips.low.size()==262 && low.size()==289 &&
            strips.high.size()==105 && high.size()==142,"strip minima");

    Table x0=glue(quad,"ABCD",{line("AB"),line("CD")});
    Table x1=glue(quad,"ABCD",{triangle("ABz"),triangle("CDz")});
    Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
    auto check=[&](Table t) { require(t==tri.full,"not every pair is available"); };
    // A green edge belongs to the aperture.
    check(glue(tri,"ABC",{{"ABxy",quad,quad.full},triangle("xyC")}));
    check(glue(tri,"ABC",{{"xyAB",quad,quad.full},triangle("xyC")}));
    for (Table a : {x0,x1}) for (Table b : {x0,x1}) {
        // One green and two red sites.
        check(glue(tri,"ABC",{{"uaAx",quad,a},{"abxyC",pent,pent.full},
                              {"buyB",quad,b}}));
        // Three red sites. Rotate a wide sector to the first position.
        for (Table c : {x0,x1})
            check(glue(tri,"ABC",{{"xyzwA",pent,pent.full},{"yuwh",quad,a},
                                  {"uvhlB",pent,leaf},{"vrlf",quad,b},
                                  {"rnfkC",pent,leaf},{"nxkz",quad,c}}));
    }
    // One blue and two red sites.
    for (Table t : high)
        check(glue(tri,"ABC",{row("uvBxyC",t),{"uxvyA",pent,leaf}}));

    // Two blue sites and one red site. Precompute compatible right
    // matchings for each left matching and each prescribed pair.
    array<array<Table,51>,4> allowed{};
    for (int i=1; i<51; ++i) for (int j=1; j<51; ++j) {
        Table outcomes=glue(tri,"ABC",{row("xyAvzi",bit(i)),row("vzjxyB",bit(j)),
                                        triangle("ijC")});
        for (; outcomes; outcomes&=outcomes-1)
            allowed[first(outcomes)][i] |= bit(j);
    }
    for (Table a : strips.low) for (Table b : low) {
        Table succeeds=0;
        for (int w=1; w<4; ++w) for (Table t=a; t; t&=t-1)
            if (allowed[w][first(t)]&b) {
                succeeds|=bit(w);
                break;
            }
        check(succeeds);
    }
    std::cout<<"Apertures with one and two blue sites "
             <<high.size()<<' '<<strips.low.size()*low.size()<<std::endl;
}

// The first three lengths after the onset of periodicity require
// distinct short and protected cases. The latter include all longer
// lengths by replacing one protected triple.
vector<Layer> expansions(Layer c) {
    vector<Layer> out;
    for (int k=c.k; k<=c.k+(c.k>=3 ? 3 : 0); k+=3)
        for (int l=c.l; l<=c.l+(c.l>=3 ? 3 : 0); l+=3)
            out.push_back({k,c.i,l,c.j});
    return out;
}

struct Geometry {
    Disk disk;
    Coloring visits;
    Charges angular;
    explicit Geometry(const Chain& shape)
        : disk(shape), visits(disk,1), angular(disk) {}

    Table unresolved(Table inner, Table requests, bool two=false) {
        Alternatives opts=two ? Coloring(disk,2).options(inner) : visits.options(inner);
        Table failures=0;
        for (Mask t=requests; t; t&=t-1) {
            Mask w=t&-t;
            if (!angular.hitting(opts[w]).empty()) failures|=w;
        }
        return failures;
    }
};

struct Walk {
    const Closure& graph;
    const Transfer& ops;
    map<Chain,Geometry> disks;
    map<pair<Chain,Table>,Table> done;
    set<pair<Chain,Table>> doubles;
    map<int,int> calls, hidden, unresolved;
    int longest=0;

    Walk(const Closure& c,const Transfer& t) : graph(c), ops(t) {}

    // A second route to the zero-omission result, using the matching
    // transitions of the unary closure on exactly this exposed shape.
    Table productResult(const Chain& shape,Table inner) const {
        Table v=inner;
        for (int pos=int(shape.size())-1; pos>=0; --pos) {
            Layer c=shape[pos];
            if (!c.pure()) {
                if (c.i) v=ops.product(ops.P,v);
                if (c.j) v=ops.product(v,ops.P);
            } else v=ops.I;
            auto leaves=[&](int n) {
                return ops.product(ops.J,ops.power(ops.product(ops.P,ops.J),n-1));
            };
            if (c.k) v=ops.product(leaves(c.k),v);
            if (c.l) v=ops.product(v,leaves(c.l));
            v=pos==0 ? ops.close(v) : ops.bridge(v);
        }
        return v;
    }


    void visit(const Chain& shape,Table inner,Table wanted) {
        Table& seen=done[{shape,inner}];
        wanted &= ~seen;
        if (!wanted) return;
        seen |= wanted;
        ++calls[int(shape.size())];
        // A failure of the proposed depth bound must stop the test,
        // never discard the continuation.
        bool end=shape.back().pure();
        require(shape.size()<=5,"unexplored continuation");
        auto it=disks.try_emplace(shape,shape).first;
        Geometry& g=it->second;
        Table raw=0;
        for (const auto& [v,m] : g.visits.options(inner))
            if (std::find(m.begin(),m.end(),0)!=m.end()) raw |= v;
        require(raw==productResult(shape,inner),"exposed coloring and transfer disagree");
        require(!(raw&wanted),"requested defect is absent");
        if (!end) ++hidden[int(shape.size())];
        Table missing=g.unresolved(inner,wanted);
        if (!missing) return;
        ++unresolved[int(shape.size())];
        if (end) {
            require(g.disk.unknown.empty(),"protected double omission");
            longest=std::max(longest,int(g.disk.faces.size()));
            for (Mask t=missing; t; t&=t-1) doubles.emplace(shape,t&-t);
            require(g.unresolved(1,missing,true)==0,"terminal orientation survives");
            return;
        }

        require(shape.size()<5,"a fifth context still needs expansion");
        int branches=0;
        auto seed=graph.seedLengths.find(inner);
        if (seed!=graph.seedLengths.end()) for (int n : seed->second) {
            Chain next=shape;
            next.push_back(pure(n));
            visit(next,1,missing);
            ++branches;
        }
        auto before=graph.prior.find(inner);
        if (before!=graph.prior.end()) for (auto [layer,child] : before->second) {
            require(graph.live.count(child),"inactive predecessor");
            for (Layer c : expansions(layer)) {
                Chain next=shape;
                next.push_back(c);
                visit(next,child,missing);
                ++branches;
            }
        }
        require(branches>0,"no source for a live profile");
    }

    void check() {
        for (const auto& issue : graph.failures)
            for (Layer c : expansions(issue.context))
                visit({c},issue.child,issue.requests);
        std::cout<<"Depth, calls, calls with a hidden K, calls needing further checks";
        for (auto [depth,n] : calls)
            std::cout<<"\n  "<<depth<<" "<<n<<" "<<hidden[depth]<<" "<<unresolved[depth];
        std::cout<<"\nDisk shapes "<<disks.size()<<", distinct visits "<<done.size()
                 <<", double omissions "<<doubles.size()
                 <<", largest terminal disk "<<longest<<" triangles\n";
        require(doubles.size()==24 && longest==29,"terminal audit count");
    }
};

}  // namespace

int main() {
    try {
        Transfer ops;
        SeedTables seeds(ops);
        Closure graph(ops,seeds);
        auto strips=checkMixed(ops,graph);
        checkOpenings(ops,strips);
        checkOpen(ops,graph);
        Walk(graph,ops).check();
        std::cout<<"All finite checks passed.\n";
    } catch (const std::exception& e) {
        std::cerr<<"Check failed. "<<e.what()<<'\n';
        return 1;
    }
}
