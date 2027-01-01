// Independent check for blue and red openings with substituted stars.
// Adapted from blue-forests/independent.cpp by Nazeeh Abdul-Hadi.
// The altered geometry code allows up to two hidden strips. The new
// ring search uses no tables, programs or data from the main checker.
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

const Basis cyclic({0,1,2,3,4}), wire({0,1}), tri({0,1,2}), quad({0,2,3,1}),
            pent({0,2,4,3,1}), hex({0,1,2,5,4,3});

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

    vector<int> last(n,-1);
    for (int i=0; i<int(pieces.size()); ++i)
        for (char label:pieces[i].ports) last[node[label]]=i;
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
            // Once an internal label has made both appearances,
            // it must be used at both or at neither.
            for (int i=out; i<n; ++i) if (last[i]==pos && d[i]==1) ok=false;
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
    array<Table,51> atRoot{}, atParent{};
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
    array<int,6> frame{};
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
        require(a!=b && a!=c && b!=c,"degenerate face");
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
        require(!unclosed || root,"open strip");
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
                    bool lock=c.k>=((unclosed && !pos) ? 9 : 10) && 4<=j && j<=6;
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
            if (unclosed && !pos) return;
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
        frame={p,a,y,center,r,g};
        finish();
    }

    // When deleting a blue site, every blue neighbor supplies two
    // consecutive rim sides. When deleting a red site, there is
    // either a top triangle (one strip) or a middle triangle (two).
    // Number the final rim in the same order as the pentagon basis.
    Disk(const vector<Chain>& arms, int flags, bool red) {
        int b=int(arms.size()), n=red ? b : 5-b;
        bool cap=red && b==1;
        int advances=b+size(flags)+int(cap);
        int p=site(), a=site(), y=site(), g=a, r=y;
        auto advance=[&]() {
            require(advances>0,"green index overflow");
            return --advances ? site() : a;
        };
        auto column=[&](int position) {
            if (flags&bit(position)) {
                int t=advance();
                add(p,g,t);
                add(r,g,t);
                g=t;
            }
        };
        vector<int> rim;
        int last=-1;
        if (red) {
            rim.push_back(side(g,r));
            column(0);
        }
        for (int i=0; i<n; ++i) {
            if (i<b) {
                // Transplant this open strip, identifying p and its
                // incoming green and red sites with the current ones.
                Disk d(arms[i],true,true);
                auto [q,left,start,x,end,right]=d.frame;
                vector<int> z(d.sites,-1);
                z[q]=p;
                z[left]=g;
                z[start]=r;
                z[right]=advance();
                for (int& v:z) if (v<0) v=site();
                for (const Face& f:d.faces) {
                    auto [u,v,w]=f.vertices;
                    add(z[u],z[v],z[w],f.number<0);
                }
                for (int v:d.unknown) unknown.insert(z[v]);
                for (int e:d.inside) {
                    const Side& t=d.sides[e];
                    inside.push_back(side(z[t.a],z[t.b]));
                }
                if (red && i==1) {
                    add(last,z[x],r);
                    rim.push_back(side(last,z[x]));
                } else rim.push_back(side(r,z[x]));
                last=z[x];
                if (!red || i+1==b) rim.push_back(side(last,z[end]));
                g=z[right];
                r=z[end];
            } else {
                int t=i+1==n ? y : site();
                add(g,r,t);
                rim.push_back(side(r,t));
                r=t;
            }
            column(i+int(red));
        }
        if (red) rim.push_back(side(r,g));
        if (cap) {
            add(p,g,a);
            rim.push_back(side(g,a));
            g=advance();
        }
        require(rim.size()==5 && g==a && !advances && (red || r==y),"open pentagon");
        outside={rim[0],rim[4],rim[1],rim[3],rim[2]};
        finish();
    }

    void finish() {
        for (int e : outside) {
            boundary.insert(sides[e].a);
            boundary.insert(sides[e].b);
        }
        require(boundary.size()==outside.size(), "repeated boundary site");
        require(ordinary<=64, "omission set too large");
        require(inside.size()%6==0,"incomplete inner boundary");
        require(sites-int(sides.size())+int(faces.size())+int(inside.size())/6==1,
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
// an omission. Each hidden strip, if present, has its own profile.
// Conversely, every such collection of visits gives these colors up to
// complement. Indeed a primal facial walk uses an even number of crossed
// edges, including at each six-sided hole filled in as one abstract face.
using Alternatives = map<Table, vector<Mask>>;
struct Coloring {
    const Disk& d;
    map<Mask,set<Matching>> signatures;
    struct Answer { Mask omitted; Table first,second,word; };
    vector<Answer> responses;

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

        require(d.inside.size()%6==0 && d.inside.size()<=12,"hidden strips");
        int n=int(d.outside.size());
        // Match only words whose used ports agree with the crossings
        // at a hole. For a missing hole the only option is the empty
        // word. The entries record singletons for both possible holes.
        array<vector<int>,64> choices;
        for (int i=0; i<51; ++i) {
            int used=0;
            for (Pair e : hex.words[i]) used |= bit(e.first)|bit(e.second);
            choices[used].push_back(i);
        }
        for (const auto& [omitted,paths] : signatures) for (const auto& m:paths) {
            int used=0;
            for (Pair e : m) used |= bit(e.first)|bit(e.second);
            used >>= n;
            for (int i:choices[used&63]) for (int j:choices[used>>6]) {
                Matching fill=hex.words[i];
                for (Pair e : hex.words[j]) fill.emplace_back(e.first+6,e.second+6);
                Table w=complete(m,fill);
                if (w) responses.push_back({omitted,bit(i),bit(j),w});
            }
        }
        signatures.clear();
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

    Alternatives options(Table firstHole=1,Table secondHole=1) const {
        Alternatives answer;
        for (const auto& entry:responses)
            if ((entry.first&firstHole) && (entry.second&secondHole))
                insertMinimal(answer[entry.word],entry.omitted);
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
    bool startsLeaf=false;
    int key() const { return 30*int(startsLeaf)+(2*weight+int(leaf))*3+special; }
};

// Saturate independent buckets for the capped weight, last station
// and capped number of special stations. Recheck all transitions from
// the final minima. A change of worklist order has no effect on this
// final inclusion test.
struct Strips { vector<Table> low, heavy; vector<Prefix> rows; };
// The forest rows cap weight at four. For the ordinary red opening
// one may cap at three, keeping both end types. The enlarged alphabet
// keeps both end types and caps at four for all opening tests.
Strips checkMixed(const Transfer& ops, const Closure& c,bool red,const vector<Prefix>* extra=nullptr) {
    Strips out;
    vector<Prefix> letters{{true,1,0,ops.J},{false,1,2,ops.wide}};
    for (Table t : c.minimum) letters.push_back({false,2,1,t});
    if (red || extra) letters[0].startsLeaf=true;
    if (extra) letters.insert(letters.end(),extra->begin(),extra->end());
    array<vector<Table>,60> rows;
    std::deque<Prefix> queue;
    auto add=[&](Prefix p) {
        if (insertMinimal(rows[p.key()],p.t)) queue.push_back(p);
    };
    auto successors=[&](Prefix p, auto emit) {
        for (int j : {0,1}) {
            Table start=j ? ops.product(p.t,ops.P) : p.t;
            for (const Prefix& next : letters) {
                if (!j && p.leaf && ((red || extra) ? next.startsLeaf : next.leaf)) continue;
                emit(Prefix{next.leaf,std::min(red ? 3 : 4,p.weight+next.weight),
                            std::min(2,p.special+next.special),ops.product(start,next.t),p.startsLeaf});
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
    for (Prefix p : letters) {
        require(p.t && !(p.t&1),"empty letter");
        verify(p);
    }
    for (int k=0; k<int(rows.size()); ++k) for (Table t : rows[k]) {
        Prefix p{bool((k/3)%2),(k%30)/6,k%3,t,k>=30};
        out.rows.push_back(p);
        successors(p,verify);
        ++count;
        if (p.special>=1 && p.weight>=3) insertMinimal(out.low,t);
        if (p.special==2 && p.weight>=3) insertMinimal(out.heavy,t);
        if (p.special!=2) continue;
        if (!extra && p.weight>=3) require(dominates(ops.bridge(t),c.safe),"mixed child");
        if (p.weight>=4) require(ops.close(t)==pent.full,"mixed root");
    }
    std::cout<<"Minimal prefixes "<<count<<", starts "<<letters.size()
             <<", extensions "<<checked-int(letters.size())<<std::endl;
    if (!extra) {
        bool ok=red ? count==799 && checked==369021 : count==829 && checked==382873;
        require(ok,"prefix totals");
    }
    return out;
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

// Legs 0,1 are the first interface. Legs 2 through 6 give the five
// exterior contacts in cyclic order. Legs 7,8 and 9,10 alternate as
// temporary cuts between consecutive pieces in a circular sweep.
struct Paths {
    array<int,11> partner;
    Paths() { partner.fill(-1); }
    bool append(int u,int v) {
        int x=partner[u], y=partner[v];
        if (x==v) return false;             // closes a cycle
        partner[u]=partner[v]=-1;
        if (x<0) x=u;
        if (y<0) y=v;
        partner[x]=y;
        partner[y]=x;
        return true;
    }
    bool clear(int u) const { return partner[u]<0 && partner[u+1]<0; }
};

struct Ring {
    array<array<Table,51>,21> partners{};
    Table missing(Table left=1, Table right=1, Table goals=pent.full) const {
        Table need=0;
        for (Table t=goals; t; t&=t-1) {
            const auto& a=partners[first(t)];
            Table m=left;
            while (m && !(a[first(m)]&right)) m&=m-1;
            if (!m) need |= t&-t;
        }
        return need;
    }
    // In the red cases frame each strip before attaching a triangle.
    // The outside order AEBDC corresponds to the basis order 02431.
    Ring() = default;
    explicit Ring(int blues) {
        for (int i=1; i<51; ++i)
        for (int j=blues==1 ? 0 : 1; j<(blues==1 ? 1 : 51); ++j) {
            Table goals=blues==1
                ? glue(pent,"AEBDC",{row("pABqDC",bit(i)),triangle("pqE")})
                : glue(pent,"AEBDC",{row("pABqvr",bit(i)),row("qvspED",bit(j)),
                                      triangle("rsC")});
            for (Mask t=goals; t; t&=t-1) partners[first(t)][i]|=bit(j);
        }
    }
    Ring(int blues,int flags,int positive) {
        // The first 'blues' sectors are strips. Bits of positive
        // specify the five-port sectors. All other sectors are leaves.
        struct Part {
            const Basis* basis;
            Table choices;
            int strip;                    // -1, 0 or 1
            vector<int> pins;
        };
        vector<Part> parts;
        Table x[2]={glue(quad,"ABCD",{line("AB"),line("CD")}),
                    glue(quad,"ABCD",{triangle("ABz"),triangle("CDz")})};
        Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
        int n=5-blues, port=2;
        for (int i=0; i<n; ++i) {
            int a=i ? 9 : 0, b=7, c=i+1==n ? 0 : 9;
            if (i<blues) {
                parts.push_back({&hex,hex.full,i,{a,a+1,port,b,b+1,port+1}});
                port+=2;
            } else {
                parts.push_back({&pent,(positive&bit(i)) ? pent.full : leaf,-1,
                                 {a,b,a+1,b+1,port++}});
            }
            parts.push_back({&quad,x[(flags>>i)&1],-1,{b,c,b+1,c+1}});
        }
        require(port==7,"wrong number of contacts");
        auto sweep=[&](auto&& rec,int pos,Paths paths,array<int,2> picked)->void {
            if (pos==int(parts.size())) {
                require(paths.clear(0) && paths.clear(7) && paths.clear(9),"unpaired cut");
                const int labels[]={0,2,4,3,1};
                Matching output;
                for (int u=2; u<=6; ++u) if (paths.partner[u]>u)
                    output.push_back(edge(labels[u-2],labels[paths.partner[u]-2]));
                Table target=pent.encode(output);
                require(target!=1,"no exterior visit");
                partners[first(target)][picked[0]] |= bit(picked[1]);
                return;
            }
            const Part& p=parts[pos];
            for (Table t=p.choices; t; t&=t-1) {
                Paths next=paths;
                bool ok=true;
                for (Pair e:p.basis->words[first(t)])
                    if (!next.append(p.pins[e.first],p.pins[e.second])) { ok=false; break; }
                if (!ok || (pos && !next.clear(p.pins[0]))) continue;
                if (pos+1==int(parts.size()) && !next.clear(0)) continue;
                if (p.strip>=0) picked[p.strip]=first(t);
                rec(rec,pos+1,next,picked);
            }
        };
        sweep(sweep,0,Paths(),array<int,2>{});
    }
};

struct Source {
    Table strip;
    Layer layer;
    Table child;
};

// Every unframed strip has one of three forms. Keep the two forms
// needing possible geometric refinement explicitly. Their first
// labels are lengths of pure strips or arcs of the child closure.
struct Panel {
    vector<Table> minimal, heavy;
    vector<Source> sources;
};
struct Families : Panel {
    vector<Source> small;        // the pure two-leaf strip or a single child
    Families(const Transfer& ops, const Closure& graph, const Strips& strips) {
        minimal=strips.low;
        heavy=strips.heavy;
        require(minimal.size()==409,"nonpure minimum count");
        const int sizes[]={0,0,5,16,31,14,9,5,2,11,7,6};
        std::cout<<"Minimum pure strip counts";
        for (int n=2; n<=11; ++n) {
            Disk disk({pure(n)},true,true);
            auto opts=Coloring(disk,2).options();
            Table raw=0;
            for (const auto& [word,v]:opts) if (dominates(0,v)) raw|=word;
            Table ladder=ops.product(ops.J,ops.power(ops.product(ops.P,ops.J),n-1));
            require(raw==ladder,"pure strip coloring");
            auto lower=Charges(disk).lowerBounds(opts,hex.full);
            require(int(lower.size())==sizes[n],"pure strip count");
            for (Table t:lower) {
                if (n==2) { small.push_back({t,pure(n),1}); continue; }
                insertMinimal(minimal,t);
                sources.push_back({t,pure(n),1});
            }
            std::cout<<" "<<lower.size();
        }
        std::cout<<", combined minimum "<<minimal.size()<<std::endl;
        require(minimal.size()==376,"combined minimum count");
        for (Table t:graph.all) small.push_back({t,Layer{0,0,0,0},t});
        for (const auto& [output,arcs]:graph.prior) for (auto [layer,input]:arcs) {
            Table t=surround(ops,layer,input);
            require(ops.bridge(t)==output && dominates(t,minimal),"unary coverage");
            sources.push_back({t,layer,input});
        }
    }

    static Table surround(const Transfer& ops,Layer c,Table t) {
        if (c.pure()) t=ops.I;
        else {
            if (c.i) t=ops.product(ops.P,t);
            if (c.j) t=ops.product(t,ops.P);
        }
        for (int j=0; j<c.k; ++j) {
            if (j) t=ops.product(ops.P,t);
            t=ops.product(ops.J,t);
        }
        for (int j=0; j<c.l; ++j) {
            if (j) t=ops.product(t,ops.P);
            t=ops.product(t,ops.J);
        }
        return t;
    }
};

// Flags i,j,k are bits 0,1,2. The left strip takes i,j and the
// right strip, if any, takes k. A leaf abutting either end of the
// interval forces the corresponding column to be present.
Table frame(const Transfer& ops,Table m,int flags,int arm) {
    if (!arm && (flags&1)) m=ops.product(ops.P,m);
    if (flags&bit(arm+1)) m=ops.product(m,ops.P);
    return m;
}
Panel redPanel(const Transfer& ops,const Strips& red,const Families& f,
               int flags,int arm,int weight,bool last,bool direct=false) {
    auto valid=[&](bool starts,bool ends) {
        return (arm || !starts || (flags&1)) && (!last || !ends || (flags&bit(arm+1)));
    };
    Panel out;
    for (Prefix p:red.rows) if (p.special && p.weight>=weight && valid(p.startsLeaf,p.leaf)) {
        Table m=frame(ops,p.t,flags,arm);
        insertMinimal(out.minimal,m);
        if (p.special==2) insertMinimal(out.heavy,m);
    }
    auto include=[&](Source s) {
        if (direct && !s.layer.pure()) return;
        if (!valid(s.layer.k>0,s.layer.pure() || s.layer.l>0)) return;
        s.strip=frame(ops,s.strip,flags,arm);
        if (s.layer.pure()) insertMinimal(out.minimal,s.strip);
        if (!direct) out.sources.push_back(s);
    };
    for (Source s:f.sources) include(s);
    if (weight==2) for (Source s:f.small) include(s);
    return out;
}

void redDirect(const Transfer& ops,const Strips& red,const Families& f) {
    Table x[2]={glue(quad,"ABCD",{line("AB"),line("CD")}),
                glue(quad,"ABCD",{triangle("ABz"),triangle("CDz")})};
    Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
    auto check=[](const vector<Piece>& pieces) {
        require(glue(pent,"AEBDC",pieces)==pent.full,"red direct join");
    };
    int tests=0;
    for (auto a:x) for (auto b:x) for (auto c:x) {
        const Piece left{"pqAa",quad,a}, first{"qvarB",pent,pent.full},
                    between{"vwrb",quad,b};
        check({left,first,between,{"whbcC",pent,pent.full},{"hdcD",quad,c},triangle("pdE")});
        ++tests;
        for (auto d:x) for (auto middle:{leaf,pent.full}) {
            check({left,first,between,{"whbcC",pent,middle},{"hdce",quad,c},
                   {"duetD",pent,pent.full},{"uptE",quad,d}});
            ++tests;
        }
    }
    std::cout<<"Red joins without a strip "<<tests;
    tests=0;
    for (int flags=0; flags<4; ++flags) {
        auto panel=redPanel(ops,red,f,flags,0,3,false,true);
        for (auto a:x) for (Table t:panel.minimal) {
            check({row("pABqvC",t),{"qrvwD",pent,pent.full},{"rpwE",quad,a}});
            ++tests;
        }
    }
    std::cout<<", one strip and a positive sector "<<tests<<std::endl;
}

// Refine failing products by looking through a child. The heavy
// rows give the desired contacts directly. Long pure children and
// substituted blue children can be assigned labels never exposed
// below. Verify this choice after recording all needed labels.
using Shape=vector<Chain>;
using Key=pair<Shape,vector<Table>>;
struct Counts {
    long cases=0, failures=0, products=0, recursions=0;
    long narrow=0, doubleChecks=0, maxDisk=0, maxDepth=0;
    set<Table> opened;
    map<int,array<int,6>> levels;
};
struct Search {
    const Transfer& ops;
    const Closure& graph;
    bool red;
    int b,flags;
    Ring rule;
    Counts& count;
    map<Key,Table> done;
    set<Key> continued, second;

    int branches(Table t) const {
        int n=0;
        auto pos=graph.seedLengths.find(t);
        if (pos!=graph.seedLengths.end()) n+=int(pos->second.size());
        auto it=graph.prior.find(t);
        if (it!=graph.prior.end()) for (const auto& c:it->second)
            n+=(1+int(c.first.k>=3))*(1+int(c.first.l>=3));
        return n;
    }
    Table product(const Chain& arm,Table t) const {
        for (int j=int(arm.size())-1; j>=0; --j) {
            t=Families::surround(ops,arm[j],t);
            if (j) t=ops.bridge(t);
        }
        return t;
    }
    static int columns(Layer c) {
        if (c.pure()) return c.k-1;
        return std::max(0,c.k-1)+c.i+std::max(0,c.l-1)+c.j;
    }
    void visit(Shape arms,vector<Table> inputs,Table wanted) {
        require(int(arms.size())==b && arms.size()==inputs.size(),"arm dimensions");
        Table& memo=done[{arms,inputs}];
        wanted&=~memo;
        if (!wanted) return;
        bool fresh=!memo;
        memo|=wanted;
        int width=size(flags)+int(red && b==1), holes=0, open=-1, depth=0;
        array<Table,2> hidden{1,1}, actual{1,1};
        for (int i=0; i<b; ++i) {
            const Chain& a=arms[i];
            depth+=int(a.size());
            for (Layer c:a) width+=columns(c);
            require(a.back().pure()==(inputs[i]==1),"chain termination");
            if (inputs[i]!=1) {
                hidden[holes++]=inputs[i];
                if (open<0 || branches(inputs[i])<branches(inputs[open])) open=i;
            }
            actual[i]=product(a,inputs[i]);
            if (red) actual[i]=frame(ops,actual[i],flags,i);
        }
        int level=depth-b+1;
        require(1<=level && level<=12,"unexplored continuation");
        auto& entry=count.levels[level];
        entry[0]+=fresh;
        entry[1]+=size(wanted);
        count.maxDepth=std::max(count.maxDepth,long(depth));
        if (!holes && width<5) {
            for (const Chain& a:arms) for (Layer v:a)
                require(v.k<6 && v.l<6,"protected interval at small width");
            if (fresh) ++count.narrow;
            entry[2]+=fresh;
            return;
        }
        if (fresh) ++count.recursions;
        Disk disk(arms,flags,red);
        require(int(disk.inside.size())==6*holes,"hole dimensions");
        Charges angular(disk);
        auto unresolved=[&](int limit,Table needed) {
            auto opts=Coloring(disk,limit).options(hidden[0],hidden[1]);
            if (limit==1) {
                Table raw=0;
                for (const auto& [w,v]:opts) if (dominates(0,v)) raw|=w;
                require(raw==(pent.full&~rule.missing(actual[0],actual[1])),
                        "ring sweep and geometry disagree");
            }
            Table fail=0;
            for (Table m=needed; m; m&=m-1)
                if (!angular.hitting(opts[m&-m]).empty()) fail|=m&-m;
            return fail;
        };
        Table left=unresolved(1,wanted);
        if (!left) return;
        count.doubleChecks+=size(left);
        entry[3]+=size(left);
        if (second.insert({arms,inputs}).second) ++entry[5];
        count.maxDisk=std::max(count.maxDisk,long(disk.faces.size()));
        left=unresolved(2,left);
        if (!left) return;
        require(open>=0,"terminal hit survives");
        if (continued.insert({arms,inputs}).second) ++entry[4];
        Table t=inputs[open];
        count.opened.insert(t);
        int branches=0;
        auto branch=[&](Layer layer,Table next) {
            Shape s=arms;
            s[open].push_back(layer);
            auto labels=inputs;
            labels[open]=next;
            visit(s,labels,left);
            ++branches;
        };
        auto seed=graph.seedLengths.find(t);
        if (seed!=graph.seedLengths.end()) for (int n:seed->second) branch(pure(n),1);
        auto it=graph.prior.find(t);
        if (it!=graph.prior.end()) for (auto [c,input]:it->second)
            for (Layer u:expansions(c)) branch(u,input);
        require(branches>0,"missing predecessor");
    }

    static vector<Layer> lengths(Layer c) {
        if (c.pure()) return {c};
        return expansions(c);
    }

    // Assign each exact source to one contained minimum. Any failed
    // product fails also for the corresponding minimum pair. In that
    // case restore the exact sources on both sides before unfolding.
    static map<Table,vector<Source>> partition(const Panel& panel) {
        map<Table,vector<Source>> bins;
        for (const Source& s:panel.sources) {
            auto it=std::find_if(panel.minimal.begin(),panel.minimal.end(),
                                 [&](Table t){ return subset(t,s.strip); });
            require(it!=panel.minimal.end(),"source without a minimum");
            bins[*it].push_back(s);
        }
        return bins;
    }
    void examine(const Panel& firstPanel,const Panel& secondPanel,bool positive=false) {
        if (!b) {
            ++count.cases;
            Table bad=rule.missing();
            if (!bad) return;
            require(!positive,"positive sector without strips");
            ++count.failures;
            visit({}, {}, bad);
            return;
        }
        const auto& base=firstPanel.minimal;
        const auto& right=secondPanel.minimal;
        for (Table h:firstPanel.heavy) for (Table v:right)
            require(!rule.missing(h,v),"heavy left");
        for (Table h:secondPanel.heavy) for (Table u:base)
            require(!rule.missing(u,h),"heavy right");
        vector<std::tuple<Table,Table,Table>> problems;
        for (Table u:base) for (Table v:right) {
            ++count.cases;
            Table bad=rule.missing(u,v);
            if (!bad) continue;
            require(!positive,"positive sector with strips");
            ++count.failures;
            problems.emplace_back(u,v,bad);
        }
        if (problems.empty()) return;
        auto leftBins=partition(firstPanel), rightBins=partition(secondPanel);
        map<Key,Table> start;
        for (auto [u,v,bad]:problems) {
            vector<Source> ls,rs;
            for (const Source& a:leftBins[u])
                if (rule.missing(a.strip,v,bad)) ls.push_back(a);
            if (b==1) {
                for (const Source& a:ls) {
                    ++count.products;
                    for (Layer c:lengths(a.layer))
                        start[Key{{{c}},{a.child}}]|=rule.missing(a.strip,1,bad);
                }
                continue;
            }
            for (const Source& a:rightBins[v])
                if (rule.missing(u,a.strip,bad)) rs.push_back(a);
            for (const Source& a:ls) for (const Source& d:rs) {
                Table need=rule.missing(a.strip,d.strip,bad);
                if (!need) continue;
                ++count.products;
                for (Layer c:lengths(a.layer)) for (Layer z:lengths(d.layer))
                    start[Key{{{c},{z}},{a.child,d.child}}]|=need;
            }
        }
        for (const auto& [key,need]:start) visit(key.first,key.second,need);
    }
};

set<Table> verify(const Transfer& ops,const SeedTables& seeds,const Closure& graph,
            const Families& family,const Strips& strips,bool red) {
    set<Table> opened;
    const Panel empty{{1},{},{}};
    if (red) redDirect(ops,strips,family);
    for (int b=red ? 1 : 0; b<=2; ++b) {
        Counts rich,leaf;
        int n=red ? b+1 : 5-b;
        for (int flags=0; flags<(1<<n); ++flags) {
            if (red) {
                auto x=redPanel(ops,strips,family,flags,0,b==1 ? 3 : 2,b==1);
                auto y=b==1 ? empty : redPanel(ops,strips,family,flags,1,2,true);
                Search query{ops,graph,true,b,flags,Ring(b),leaf,{},{},{}};
                query.examine(x,y);
                continue;
            }
            const Panel& y=b==2 ? static_cast<const Panel&>(family) : empty;
            // Rotate a positive sector to the start if b=0. A second
            // nonadjacent positive sector suffices. Otherwise sectors
            // 2,3,4 are leaves after rotating a possible adjacent pair
            // into positions 0,1. Columns 2 and 3 are then mandatory.
            auto positive=[&](int mask) {
                Search query{ops,graph,false,b,flags,Ring(b,flags,mask),rich,{},{},{}};
                query.examine(family,y,true);
            };
            if (!b) {
                if ((flags&12)==12) positive(1);
                positive(5);
            } else {
                for (int p=b; p<n; ++p) positive(1<<p);
            }
            if (!b && flags!=31) continue;
            if (b==1 && (flags&6)!=6) continue;
            Search query{ops,graph,false,b,flags,Ring(b,flags,0),leaf,{},{},{}};
            query.examine(family,y);
        }
        opened.insert(leaf.opened.begin(),leaf.opened.end());
        std::cout<<(red ? "Red" : "Blue")<<" opening, strips "<<b;
        if (!red) std::cout<<", with positive sector "<<rich.cases;
        std::cout<<", base products "<<leaf.cases<<", failing minima "<<leaf.failures
                 <<", source products "<<leaf.products<<"\n"
                 <<"  Visits "<<leaf.recursions<<", narrow "<<leaf.narrow
                 <<", two-omission tests "<<leaf.doubleChecks
                 <<", largest two-omission disk "<<leaf.maxDisk
                 <<", max total depth "<<leaf.maxDepth
                 <<", exposed labels "<<leaf.opened.size()<<std::endl;
        std::cout<<"  Level: records, requests, excluded, pair tests, continuing, pair records\n";
        for (const auto& [level,v]:leaf.levels) {
            std::cout<<"    "<<level<<":";
            for (int n:v) std::cout<<" "<<n;
            std::cout<<"\n";
        }
    }
    vector<Table> terminal;
    for (Table v:graph.all) if (!opened.count(v)) terminal.push_back(v);
    for (int n=5; n<=12; ++n) for (Table u:seeds.child[n])
        require(dominates(u,terminal),"long pure seed without terminal");

    std::cout<<"Distinct exposed labels "<<opened.size()
             <<", available terminals "<<terminal.size()<<std::endl;
    return opened;
}

// A full chamber installed at a blue site replaces the fan of five
// triangles. Its five contacts in cyclic order are the bottom ports
// of the sectors, followed by one root port or the two child ports.
// At a neighboring strip, remove both bridge triangles and use its
// unframed product. There can be at most two such strips.
void markedBlue(const Closure& graph,const SeedTables& seeds,
                const Families& family,const set<Table>& exposed) {
    vector<Table> ends;
    for (Table t:graph.all)
        if (!exposed.count(t) && !graph.live.count(t)) ends.push_back(t);
    for (int n=5; n<=12; ++n) for (Table t:seeds.child[n])
        require(dominates(t,ends),"no common label for a long pure child");

    require(ends.size()==514,"common terminal count");
    std::cout<<"Common terminal choices "<<ends.size()<<std::endl;

    Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
    Table x[2]={glue(quad,"ABCD",{line("AB"),line("CD")}),
                glue(quad,"ABCD",{triangle("ABz"),triangle("CDz")})};
    for (bool root:{false,true}) {
        long tested=0, shapes=0;
        int smallest=50;
        auto examine=[&](const string& word,int flags) {
            int n=int(word.size());
            for (int i=1; i<n; ++i)
                if (word[i-1]=='L' && word[i]=='L' && !(flags&bit(i-1))) return;
            ++shapes;
            int arms=int(std::count(word.begin(),word.end(),'M'));
            auto run=[&](Table m,Table q) {
                char label='a';
                auto fresh=[&]() {
                    char a=label++, b=label++;
                    return string{a,b};
                };
                vector<Piece> pieces;
                string left=root ? "AC" : "AB", bottom;
                bool firstStrip=true;
                for (int i=0; i<n; ++i) {
                    string right=i+1==n ? (root ? "BD" : "DE") : fresh();
                    if (word[i]=='M') {
                        char a=label++, b=label++;
                        bottom+=a;
                        bottom+=b;
                        pieces.push_back(row(left+a+right+b,firstStrip ? m : q));
                        firstStrip=false;
                    } else {
                        bottom+=label++;
                        string pins{left[0],right[0],left[1],right[1],bottom.back()};
                        pieces.push_back({pins,pent,word[i]=='L' ? leaf : pent.full});
                    }
                    if (i+1==n) continue;
                    left=fresh();
                    string pins{right[0],left[0],right[1],left[1]};
                    pieces.push_back({pins,quad,x[(flags>>i)&1]});
                }
                bottom+=root ? "E" : "FC";
                require(bottom.size()==5,"wrong pentagon");
                string chamber{bottom[0],bottom[4],bottom[1],bottom[3],bottom[2]};
                pieces.push_back({chamber,pent,pent.full});
                return root ? glue(pent,"ABCDE",pieces) : glue(hex,"ABCDEF",pieces);
            };
            auto check=[&](Table result) {
                smallest=std::min(smallest,size(result));
                require(root ? result==pent.full : dominates(result,ends),
                        "missing marked-blue conclusion");
                ++tested;
            };
            if (!arms) {
                check(run(0,0));
                return;
            }
            if (arms==1) {
                array<Table,51> image{};
                for (int i=1; i<51; ++i) image[i]=run(bit(i),0);
                for (Table v:family.minimal) {
                    Table out=0;
                    for (Table t=v; t; t&=t-1) out|=image[first(t)];
                    check(out);
                }
                return;
            }
            require(root && arms==2,"wrong marked-blue shape");
            Ring pair;
            for (int i=1; i<51; ++i) for (int j=1; j<51; ++j) {
                Table out=run(bit(i),bit(j));
                for (Table t=out; t; t&=t-1) pair.partners[first(t)][i]|=bit(j);
            }
            for (Table v:family.minimal) for (Table w:family.minimal)
                check(pent.full&~pair.missing(v,w));
        };
        auto enumerate=[&](auto&& rec,const string& word,int left)->void {
            if (!left) {
                for (int f=0; f<(1<<(word.size()-1)); ++f) examine(word,f);
                return;
            }
            rec(rec,word+"L",left-1);
            rec(rec,word+"W",left-1);
            if (left>=2) rec(rec,word+"M",left-2);
        };
        enumerate(enumerate,"",root ? 4 : 3);
        require(root ? tested==304047 && smallest==20 : tested==3057 && smallest==47,
                "marked blue counts");
        std::cout<<"Marked blue "<<(root ? "root" : "child")<<", shapes "<<shapes
                 <<", products "<<tested<<", smallest table "<<smallest<<std::endl;
    }
}

// The new letters enter at h=2. An end leaf forces its column.
// The arrays h and z implement replacement on one or both sides
// of a blue edge. The five-letter chamber words below are cyclic.
// The other pentagonal words use the order 02431 as before.
struct Moves {
    array<Table,51> h{}, z{}, reflected{};
    Piece x[2]={{"",quad,glue(quad,"ABCD",{line("AB"),line("CD")})},
                {"",quad,glue(quad,"ABCD",{triangle("ABu"),triangle("CDu")})}};
    Piece column(const string& pin,int i) const { return {pin,quad,x[i].table}; }
    static Piece chamber(const string& s) { return {s,cyclic,cyclic.full}; }
    static Piece wide(const string& s) { return {s,pent,pent.full}; }
    Moves() {
        for (int i=1; i<51; ++i) {
            h[i]=glue(hex,"ABCDEF",{chamber("BCjkh"),row("AhkDEz",bit(i)),triangle("jzF")});
            z[i]=glue(hex,"ABCDEF",{chamber("BCjkh"),row("AhkDlm",bit(i)),chamber("lmjFE")});
            reflected[i]=glue(hex,"ABCDEF",{row("DEFABC",bit(i))});
        }
    }
    static Table image(const array<Table,51>& op,Table m) {
        Table t=0;
        for (;m;m&=m-1) t|=op[first(m)];
        return t;
    }
    vector<Prefix> direct() const {
        Table d=glue(hex,"ABCDEF",{chamber("BCFEz"),triangle("ADz")});
        vector<Prefix> fixed{{true,2,2,d,true}};
        for (int i:{0,1}) {
            Table v=glue(hex,"ABCDEF",{chamber("BCFjk"),column("Agkh",i),wide("gDhEj")});
            if (!i) {
                fixed.push_back({false,2,2,v,true});
                fixed.push_back({true,2,2,image(reflected,v),false});
            } else require(fixed[1].t==v,"column-dependent mixed red letter");
        }
        require(d==image(reflected,d),"asymmetric leaf pair");
        Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
        auto full=[](const vector<Piece>& parts) {
            require(glue(pent,"ABCDE",parts)==pent.full,"red chord");
        };
        for (int i:{0,1}) {
            full({chamber("CEkht"),triangle("Agt"),column("glhj",i),wide("lBjDk")});
            for (int j:{0,1}) {
                full({chamber("hiEkg"),wide("AbCdi"),column("bldh",i),column("lmgf",j),
                      wide("mBfDk")});
                for (Table y:{leaf,pent.full})
                    full({chamber("CEtkh"),column("Alhj",i),wide("lmjnk"),
                          column("mbnc",j),{"bBcDt",pent,y}});
            }
        }
        return fixed;
    }
};


// At a two-blue red opening, the red site on the other side of
// the same blue edge may itself be replaced. No bridge triangle
// remains. Both strips have minimum weight one, and each takes
// its own two end columns. A single J forces both of its columns.
// Its raw table includes its top wire, so no angular test is made
// on a strip whose two ends represent the same green contact.
void oppositeRed(const Transfer& ops,const vector<Prefix>& pool) {
    vector<Table> framed;
    int single=0;
    for (Prefix p:pool) {
        require(p.weight>=1,"opposed weight");
        for (int i=int(p.startsLeaf); i<=1; ++i)
        for (int j=int(p.leaf); j<=1; ++j) {
            if (p.weight==1 && !p.special) {
                require(p.t==ops.J && i && j,"unframed one-letter leaf");
                ++single;
            }
            insertMinimal(framed,frame(ops,p.t,i+2*j,0));
        }
    }
    require(single==1,"missing one-letter test");
    Ring pair;
    for (int i=1; i<51; ++i) for (int j=1; j<51; ++j) {
        Table t=glue(pent,"AEBDC",{row("pABqhk",bit(i)),row("qljpED",bit(j)),
                                   Moves::chamber("hkCjl")});
        for (;t;t&=t-1) pair.partners[first(t)][i] |= bit(j);
    }
    for (Table a:framed) for (Table b:framed)
        require(!pair.missing(a,b),"opposed red opening");
    std::cout<<"Opposed red opening, framed tables "<<framed.size()
             <<", products "<<framed.size()*framed.size()<<std::endl;
}

Strips redSlots(const Transfer& ops,const Closure& graph,Families& family) {
    Moves moves;
    vector<Prefix> fixed=moves.direct();
    map<std::tuple<int,bool,bool>,vector<Table>> added;
    for (int round=1;; ++round) {
        require(round<=30,"letter closure not yet achieved");
        vector<Prefix> letters=fixed;
        for (const auto& [key,row]:added) {
            auto [weight,a,b]=key;
            for (Table t:row) letters.push_back({b,weight,2,t,a});
        }
        auto all=checkMixed(ops,graph,false,&letters);
        bool changed=false;
        int children=0;
        vector<Prefix> sub;
        for (Prefix p:all.rows) if (p.special || p.weight==1) sub.push_back(p);
        auto pure=[&](const Source& s) {
            if (s.layer.pure()) sub.push_back({true,std::min(4,s.layer.k),0,s.strip,true});
        };
        for (const Source& s:family.small) pure(s);
        for (const Source& s:family.sources) pure(s);

        // The final scan certifies closure directly, with every
        // new profile containing a listed profile of the same type.
        for (Prefix p:sub) {
            if (p.special==2 && p.weight>=3) {
                changed |= insertMinimal(added[{2,false,false}],ops.bridge(p.t));
                ++children;
            }
            for (int i=int(p.startsLeaf); i<=1; ++i) {
                Table m=i ? ops.product(ops.P,p.t) : p.t;
                if (p.weight>=2) {
                    children+=2;
                    Table t=Moves::image(moves.h,m);
                    changed |= insertMinimal(added[{3,true,false}],t);
                    changed |= insertMinimal(added[{3,false,true}],Moves::image(moves.reflected,t));
                }
                for (int j=int(p.leaf); j<=1; ++j) {
                    ++children;
                    if (!p.special && p.weight==1)
                        require(i && j && p.t==ops.J,"one-leaf double replacement");
                    Table v=j ? ops.product(m,ops.P) : m;
                    changed |= insertMinimal(added[{4,true,true}],Moves::image(moves.z,v));
                }
            }
        }
        std::cout<<"Chamber closure "<<round<<", child tests "<<children
                 <<", minimum letters by class";
        for (const auto& entry:added) std::cout<<" "<<entry.second.size();
        std::cout<<std::endl;
        if (changed) continue;
        require(letters.size()==40 && all.rows.size()==949,"letter closure counts");
        // Each non-symmetric word has a legal reflection, with end
        // types exchanged. Confirm it has a representative as well.
        for (Prefix p:all.rows) {
            Table reflected=Moves::image(moves.reflected,p.t);
            auto good=[&](Prefix q) {
                return p.leaf==q.startsLeaf && p.startsLeaf==q.leaf &&
                       p.weight==q.weight && p.special==q.special &&
                       reflected==q.t;
            };
            require(std::any_of(all.rows.begin(),all.rows.end(),good),"missing reflection");
        }
        oppositeRed(ops,sub);
        family.heavy=all.heavy;
        family.minimal=all.low;
        for (Prefix p:sub) if (!p.special && p.weight>=3) insertMinimal(family.minimal,p.t);
        require(family.minimal.size()==379,"extended strip count");
        std::cout<<"Unframed minima "<<family.minimal.size()<<", heavy "
                 <<family.heavy.size()<<std::endl;
        // Approaching a mixed chamber through the red chord. The
        // final column is mandatory for an ordinary last leaf.
        array<Table,51> chord[2]{};
        for (int j:{0,1}) for (int k=1;k<51;++k)
            chord[j][k]=glue(pent,"ABCDE",{row("ACstvw",bit(k)),moves.column("tBvk",j),
                                             Moves::chamber("kwsED")});
        int count=0, exceptional=0;
        for (Prefix p:sub) if (p.special==2 && p.weight>=3)
            for (int j=int(p.leaf); j<=1; ++j)
                require(Moves::image(chord[j],p.t)==pent.full,"heavy opposite chord");
        for (Source s:family.sources) {
            for (int j=int(s.layer.pure() || s.layer.l); j<=1; ++j) {
                Table y=Moves::image(chord[j],s.strip);
                if (y!=pent.full) {
                    ++exceptional;
                    auto c=s.layer;
                    Table label=s.child, bad=pent.full&~y;
                    require(!j && c.k==2 && !c.l && c.i==0 && c.j==0,"opposite chord form");
                    require(bad==pent.encode({{3,4}}),"opposite chord request");
                    require(graph.live.count(label) && !graph.seedLengths.count(label),
                            "unexpandable opposite chord");
                    const auto& prev=graph.prior.at(label);
                    require(prev.size()==2,"opposite chord predecessor count");
                    for (auto [layer,t]:prev) {
                        require(layer.k==1 && !layer.l && !layer.i && !layer.j,"predecessor");
                        // The first two J's surround a P. Face 5 is
                        // their second upper triangle, 6 is the next
                        // J's bottom triangle and 8 the left bridge.
                        Disk disk({c,layer},true,true);
                        auto routes=Coloring(disk,1).options(t);
                        vector<Mask> gaps;
                        for (const auto& [word,options]:routes)
                            if (Moves::image(chord[0],word)&bad)
                                for (Mask m:options) insertMinimal(gaps,m);
                        vector<Mask> three{bit(5),bit(6),bit(8)};
                        for (Mask g:three)
                            require(std::find(gaps.begin(),gaps.end(),g)!=gaps.end(),
                                    "missing single omission");
                        require(Charges(disk).hitting(three).empty(),"opposite chord survives");
                    }
                    std::cout<<"Opposite chord, expanded label "<<label
                             <<", two predecessors and three omissions each"<<std::endl;
                }
                ++count;
            }
        }
        require(exceptional==1,"opposite chord count");
        std::cout<<"Opposite chord tests on pure and one-child strips "<<count<<std::endl;
        return all;
    }
}

// Triangular openings and cycles in the noncentral sphere.
// Included in the anonymous namespace of the independent checker.
// A separate disjoint-set scan allows a single closed component.
// The low bit denotes that cycle. Higher bits denote open requests.
Table gateOutcomes(const string& exterior, const vector<Piece>& pieces) {
    const Basis& basis = exterior.size() == 3 ? tri : quad;
    map<char,int> at;
    auto add = [&](char c) {
        int id = int(at.size());
        at.emplace(c,id);
    };
    for (char c : exterior) add(c);
    for (const Piece& part : pieces) for (char c : part.ports) add(c);
    int count = int(at.size()), boundary = int(exterior.size());
    vector<int> uses(count), last(count,-1);
    for (int j=0; j<int(pieces.size()); ++j)
        for (char c : pieces[j].ports) {
            ++uses[at[c]];
            last[at[c]]=j;
        }
    for (int j=0; j<count; ++j)
        require(uses[j] == (j<boundary ? 1 : 2), "triangular join multiplicity");
    Table result=0;
    auto visit=[&](auto&& recurse, int j, Components links, vector<int> deg)->void {
        if (j==int(pieces.size())) {
            map<int,vector<int>> ends;
            for (int a=0; a<count; ++a) if (deg[a]) {
                auto& row=ends[links.find(a)];
                if (a<boundary) row.push_back(a);
            }
            if (ends.size()==1 && ends.begin()->second.empty()) {
                result |= 1;
                return;
            }
            Matching route;
            for (const auto& entry : ends) {
                const auto& row = entry.second;
                if (row.size()!=2) return;
                route.emplace_back(row[0],row[1]);
            }
            if (!route.empty()) result |= basis.encode(route);
            return;
        }
        const auto& part=pieces[j];
        for (Table active=part.table; active; active&=active-1) {
            Components next=links;
            vector<int> d=deg;
            for (Pair e : part.basis.words[first(active)]) {
                int u=at[part.ports[e.first]], v=at[part.ports[e.second]];
                next.unite(u,v);
                ++d[u];
                ++d[v];
            }
            bool valid=true;
            for (int i=boundary; i<count; ++i)
                if (last[i]==j && d[i]==1) valid=false;
            if (valid) recurse(recurse,j+1,next,d);
        }
    };
    visit(visit,0,Components(count),vector<int>(count));
    return result;
}


// For one or two variable strips tabulate compatible matching pairs.
long long gate(const string& out, vector<Piece> parts,
               vector<Table> left={1}, vector<Table> right={1}) {
    const bool a=!parts[0].table, b=!parts[1].table;
    require(!b || a,"strip positions");
    Table expected=out.size()==3 ? tri.full|1 : quad.full;
    array<array<Table,51>,10> matrix{};
    for (int x=a?1:0; x<(a?51:1); ++x) for (int y=b?1:0; y<(b?51:1); ++y) {
        if (a) parts[0].table=bit(x);
        if (b) parts[1].table=bit(y);
        Table possible=gateOutcomes(out,parts);
        for (Table m=expected&possible; m; m&=m-1)
            matrix[first(m)][x] |= bit(y);
    }
    for (Table m=expected; m; m&=m-1) {
        const auto& test=matrix[first(m)];
        for (Table u : left) {
            Table found=0;
            for (Table x=u; x; x&=x-1) found |= test[first(x)];
            for (Table v : right) require(v&found,"missing triangular or cyclic route");
        }
    }
    return static_cast<long long>(left.size())*static_cast<long long>(right.size());
}


void triangularGates(const Transfer& ops, const Strips& broad, const Families& family) {
    Moves moves;
    vector<Prefix> rows;
    for (Prefix p : broad.rows) if (p.special || p.weight==1) rows.push_back(p);
    auto include=[&](const Source& s) {
        if (s.layer.pure()) rows.push_back({true,s.layer.k,0,s.strip,true});
    };
    for (auto& s : family.small) include(s);
    for (auto& s : family.sources) include(s);
    auto strip=[&](int minimum, const string& frame) {
        vector<Table> choices;
        auto legal=[](char flag,int value,bool leaf) {
            if (flag=='-') return !value;
            return flag=='*' || !leaf || value;
        };
        for (Prefix p : rows) if (p.weight>=minimum) {
            for (int i : {0,1}) if (legal(frame[0],i,p.startsLeaf))
                for (int j : {0,1}) if (legal(frame[1],j,p.leaf)) {
                    Table z = i ? ops.product(ops.P,p.t) : p.t;
                    insertMinimal(choices,j ? ops.product(z,ops.P) : z);
                }
        }
        require(!choices.empty(),"empty family at a triangular gate");
        return choices;
    };
    auto col=[&](const string& s,int i){ return moves.column(s,i); };
    auto f=[](const string& s){ return Moves::chamber(s); };
    auto w=[](const string& s){ return Moves::wide(s); };
    auto l=[](const string& s) {
        Table leaf=glue(pent,"ABCDE",{line("AB"),triangle("CDE")});
        return Piece{s,pent,leaf};
    };

    long long fixed=0, one=0, two=0;
    fixed+=gate("ABC",{{"ABxy",quad,quad.full},triangle("xyC")});
    fixed+=gate("ABC",{{"xyAB",quad,quad.full},triangle("xyC")});
    for (int i : {0,1}) for (int j : {0,1}) {
        fixed+=gate("ABC",{col("uaAx",i),w("abxyC"),col("buyB",j)});
        fixed+=gate("pqAa",{w("qvarB"),col("vwrb",i),w("whbcC"),col("hdcD",j),
                           triangle("pdE"),f("ABCDE")});
        for (int k : {0,1}) {
            fixed+=gate("ABC",{w("xyzwA"),col("yuwh",i),l("uvhlB"),col("vrlf",j),
                               l("rnfkC"),col("nxkz",k)});
            fixed+=gate("pdE",{col("pqAa",i),w("qvarB"),col("vwrb",j),w("whbcC"),
                               col("hdcD",k),f("ABCDE")});
            for (int pos : {0,1}) {
                Piece center=pos ? w("whbcC") : l("whbcC");
                fixed+=gate("pqAa",{w("qvarB"),col("vwrb",i),center,col("hdce",j),
                                    w("duetD"),col("uptE",k),f("ABCDE")});
            }
        }
    }

    one+=gate("pqE",{row("pABqDC",0),f("ABCDE")},strip(3,"++"));
    one+=gate("pqAa",{row("qaBvDC",0),triangle("pvE"),f("ABCDE")},strip(3,"-+"));
    for (int i : {0,1})
        one+=gate("pqAa",{row("qaBtvC",0),w("trvwD"),col("rpwE",i),f("ABCDE")},
                  strip(3,"-*"));
    one+=gate("rpwE",{row("pABqvC",0),w("qrvwD"),f("ABCDE")},strip(3,"+*"));
    one+=gate("ABC",{row("uvBxyC",0),l("uxvyA")},strip(4,"++"));
    one+=gate("ABC",{row("uvBxyC",0),w("uxvyA")},strip(4,"**"));

    two+=gate("pqAa",{row("qaBtvr",0),row("tvspED",0),triangle("rsC"),f("ABCDE")},
              strip(2,"-*"),strip(2,"-+"));
    two+=gate("pqAa",{row("qaBtsr",0),row("tuvpED",0),f("srCvu"),f("ABCDE")},
              strip(1,"-+"),strip(1,"++"));
    two+=gate("ABC",{row("xyAvzi",0),row("vzjxyB",0),triangle("ijC")},
              strip(3,"--"),strip(3,"**"));
    two+=gate("ABC",{row("pqAuvs",0),row("uwtpqB",0),f("vsCtw")},
              strip(2,"-+"),strip(2,"+*"));
    std::cout<<"Triangular openings and cycles: fixed "<<fixed<<", single "<<one
             <<", paired "<<two<<std::endl;
    require(fixed==42 && one==2534 && two==781684,"triangular test count");
}

}  // namespace

int main() {
    try {
        Transfer ops;
        SeedTables seeds(ops);
        Closure graph(ops,seeds);
        auto strips=checkMixed(ops,graph,false);
        checkMixed(ops,graph,true);
        Families family(ops,graph,strips);
        auto broad=redSlots(ops,graph,family);
        auto blue=verify(ops,seeds,graph,family,broad,false);
        auto red=verify(ops,seeds,graph,family,broad,true);
        red.insert(blue.begin(),blue.end());
        markedBlue(graph,seeds,family,red);
        triangularGates(ops,broad,family);
        std::cout<<"All red, blue, chamber and triangular checks passed.\n";
    } catch (const std::exception& e) {
        std::cerr<<"Check failed. "<<e.what()<<'\n';
        return 1;
    }
}
