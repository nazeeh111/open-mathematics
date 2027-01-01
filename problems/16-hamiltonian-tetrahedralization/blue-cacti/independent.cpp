// Independent finite audit for triangular cactus blocks.
// Compile with a C++17 compiler, for example
//   clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic independent.cpp -o independent
//   ./independent mixedbases.txt
//
// The two supplied lists are candidate lower bounds only.
// Geometry is rebuilt on triangulated disks by assigning colors to sites.
// The checker reconstructs the forest child closure, the pure triangle
// lower bounds, the algebra of mixed arms and the remaining cases with
// one hidden input. The geometric lemmas justifying each individual rule
// are in the article. No certificate of a successful search is assumed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

namespace {
using Mask = uint64_t;
using Family = vector<Mask>;
using Words = vector<string>;
using Port = pair<int,int>;
using Map = array<Mask,51>;
constexpr Mask bit(int i) {return Mask(1)<<i;}
constexpr Mask whole = bit(51)-2;
int first(Mask m) {return __builtin_ctzll(m);}
int sizeOf(Mask m) {return __builtin_popcountll(m);}
void insist(bool ok,const string& issue) {
    if (!ok) throw runtime_error(issue);
}
bool below(Mask a,Mask b) {return !(a & ~b);}
bool containsAny(Mask m,const Family& lower) {
    for (Mask q:lower) if (below(q,m)) return true;
    return false;
}
bool meetsAll(Mask m,const Family& demand) {
    for (Mask q:demand) if (!(m&q)) return false;
    return true;
}
bool offer(Family& current,Mask m) {
    if (containsAny(m,current)) return false;
    current.erase(remove_if(current.begin(),current.end(),
                [m](Mask q){return below(m,q);}),current.end());
    current.push_back(m);
    return true;
}
Mask applyMap(const Map& f,Mask m) {
    Mask result=0;
    for (;m;m&=m-1) result|=f[first(m)];
    return result;
}

Words planar(string order) {
    // Match each numbered port or leave it unused. Test crossings by
    // the interlacing of endpoints in the specified boundary order.
    Words result;
    int n=int(order.size());
    auto recurse = [&](auto&& self,int k,int used,string word)->void {
        if (k==n) {result.push_back(word); return;}
        self(self,k+1,used,word);
        if (used&(1<<k)) return;
        for (int j=k+1;j<n;++j) if (!(used&(1<<j))) {
            char a='0'+k,b='0'+j;
            auto bounds=minmax({order.find(a),order.find(b)});
            auto between=[&](char x){return bounds.first<order.find(x) && order.find(x)<bounds.second;};
            bool valid=true;
            for (size_t i=0;i<word.size();i+=2)
                if (between(word[i])!=between(word[i+1])) valid=false;
            if (valid) self(self,k+1,used|(1<<j),word+a+b);
        }
    };
    recurse(recurse,0,0,"");
    sort(result.begin(),result.end());
    return result;
}

const Words six=planar("012543");
const Words five=[](){auto v=planar("02431");v.erase(v.begin());return v;}();
const Words wire={"","01"},tri={"01","02","12"};
Mask code(const string& s,const Words& words=six) {
    auto it=lower_bound(words.begin(),words.end(),s);
    if (it==words.end() || *it!=s) throw runtime_error("unknown matching "+s);
    return bit(int(it-words.begin()));
}
Mask mirror(Mask m) {
    Mask out=0;
    for (;m;m&=m-1) {
        string word=six[first(m)],z;
        Words pairs;
        for (size_t i=0;i<word.size();i+=2) {
            string p;
            for (int j=0;j<2;++j) p+='0'+(word[i+j]-'0'+3)%6;
            if (p[0]>p[1]) swap(p[0],p[1]);
            pairs.push_back(p);
        }
        sort(pairs.begin(),pairs.end());
        for (const auto& p:pairs) z+=p;
        out|=code(z);
    }
    return out;
}

// General contraction on abstract ports. Letters A through F are exterior.
// A connected component with no exterior end would be a closed walk.
struct Join {
    int parent[64],deg[64]{};
    Join() {iota(parent,parent+64,0);}
    int root(int u)const {while (u!=parent[u]) u=parent[u];return u;}
    bool add(const string& labels,const string& route) {
        for (size_t i=0;i<route.size();i+=2) {
            int u=labels.at(route[i]-'0')-'A',v=labels.at(route[i+1]-'0')-'A';
            if (++deg[u]>2 || ++deg[v]>2) return false;
            u=root(u); v=root(v);
            if (u==v) return false;
            parent[u]=v;
        }
        return true;
    }
    string finish(int n)const {
        for (int i=0;i<64;++i) if (deg[i]&&deg[i]!=(i<n?1:2)) return "!";
        string out;
        for (int a=0;a<n;++a) if (deg[a]) {
            for (int b=a+1;b<n;++b) if (deg[b] && root(a)==root(b)) {
                out+='0'+a;out+='0'+b;
            }
        }
        return out;
    }
};
template<typename Visitor>
void glue(int n,const vector<pair<string,Words>>& pieces,Visitor visit) {
    auto recurse=[&](auto&& self,const Join& current,size_t index)->void {
        if (index==pieces.size()) {
            string w=current.finish(n);
            if (w!="!") visit(w);
            return;
        }
        const auto& [labs,words]=pieces[index];
        for (auto& w:words) {
            Join next=current;
            if (next.add(labs,w)) self(self,next,index+1);
        }
    };
    recurse(recurse,Join(),0);
}
Mask contracted(int n,const vector<pair<string,Words>>& pieces) {
    Mask m=0;
    glue(n,pieces,[&](auto& w){m|=code(w,n==5?five:six);});
    return m;
}


// Expand single-input maps once. Compact binary products are composed by
// Boolean disjunction over compatible matchings on the opposite side.
struct Binary {
    array<Map,51> single{};
    Map useful{};
    void index() {
        for (int i=0;i<51;++i)
            for (int j=0;j<51;++j)
                if (single[i][j]) useful[i]|=bit(j);
    }
    Mask operator()(Mask a, Mask b)const {
        Mask out=0;
        for (;a;a&=a-1) {
            int i=first(a);
            out|=applyMap(single[i],b & useful[i]);
        }
        return out;
    }
};
struct Context {
    int cost;
    Mask left,right;
    Map root{},bridge{};
};
struct Algebra {
    Binary times,block;
    Map close{},bridge{},cap{};
    Family k2,k3;
    array<Family,5> demands;
    vector<Context> contexts;
    Mask leaf,wide,column,id;
    explicit Algebra(istream& source) {
        insist(five.size()==20 && six.size()==51,"number of matchings");
        int n,m;
        if (!(source>>n>>m) || n!=286 || m!=121) throw runtime_error("basis sizes");
        for (int i=0;i<n+m;++i) {
            Mask a;
            if (!(source>>a) || !a || (a & ~whole)) throw runtime_error("invalid lower bound");
            (i<n?k2:k3).push_back(a);
        }
        string stray;
        insist(!(source>>stray),"trailing certificate entries");
        for (auto f:{k2,k3}) {
            for (auto a:f) {
                insist(containsAny(mirror(a),f),"reflection of basis");
                for (auto b:f) if (a!=b) insist(!below(a,b),"dominated table");
            }
            insist(set<Mask>(f.begin(),f.end()).size()==f.size(),"duplicate table");
        }

        id=contracted(6,{{"AD",wire},{"BE",wire},{"CF",wire}});
        leaf=contracted(6,{{"AD",wire},{"BEu",tri},{"CFu",tri}});
        column=contracted(6,{{"ADu",tri},{"BEu",tri},{"CF",wire}});
        wide=contracted(6,{{"ADBEx",five},{"CFx",tri}});
        for (int i=0;i<51;++i) {
            Words s={six[i]};
            close[i]=contracted(5,{{"ACuBDv",s},{"uvE",tri}});
            bridge[i]=contracted(6,{{"ABuDEv",s},{"uCx",tri},{"vFx",tri}});
            glue(5,{{"pABqCD",s},{"pqE",tri}},[&](const string& w){
                if (w.size()==2) cap[i]|=code(w);
            });
            for (int j=0;j<51;++j) {
                Words t={six[j]};
                times.single[i][j]=contracted(6,{{"ABCuvw",s},{"uvwDEF",t}});
                block.single[i][j]=contracted(6,{
                    {"ABlabr",s},{"abmDEn",t},
                    {"Clx",tri},{"rmy",tri},{"nFz",tri},{"xyz",tri}});
            }
        }
        times.index();
        block.index();
        for (int i=0;i<51;++i) {
            insist(times(bit(i),id)==bit(i)&&times(id,bit(i))==bit(i),"identity");
            for (int j=0;j<51;++j) {
                auto a=block.single[i][j];
                insist(mirror(a)==block(mirror(bit(j)),mirror(bit(i))),"reflection of block");
            }
        }

        auto repeat=[&](Mask u,int n) {
            Mask v=id;
            while (n--) v=times(v,u);
            return v;
        };
        for (auto u:{times(column,leaf),times(leaf,column)})
            insist(repeat(u,3)==repeat(u,6),"periodic interval");
        insist(pure(3)==pure(6),"pure word period");
        inverse();
    }
    Mask pure(int n) const {
        Mask s=leaf;
        for (int k=1;k<n;++k) s=times(s,times(column,leaf));
        return s;
    }
    Mask framed(Mask a,Mask b,int flags) const {
        if (flags&1) a=times(column,a);
        if (flags&2) b=times(column,b);
        if (flags&4) b=times(b,column);
        return block(a,b);
    }
    bool accepted(Mask m,int k)const {return meetsAll(m,demands.at(k));}
    void inverse() {
        auto sides=[&](bool left) {
            vector<pair<int,Mask>> list{{0,id}};
            for (int n=1;n<=5;++n) for (Mask p:{id,column})
                list.emplace_back(n,left?times(pure(n),p):times(p,pure(n)));
            return list;
        };
        for (auto [a,l]:sides(true)) for (auto [b,r]:sides(false)) {
            Context h{a+b,l,r};
            for (int i=1;i<=50;++i) {
                auto m=times(l,times(bit(i),r));
                for (Mask y=applyMap(close,m);y;y&=y-1) h.root[first(y)]|=bit(i);
                for (Mask z=applyMap(bridge,m);z;z&=z-1) h.bridge[first(z)]|=bit(i);
            }
            contexts.push_back(h);
        }
        for (int d=2;d<=4;++d) {
            auto& here=demands[d];
            for (auto& c:contexts) if (c.cost+d>=4)
                for (int j=0;j<20;++j) offer(here,c.root[j]);
            bool again=true;
            while (again) {
                again=false;
                Family keep=demands[2];
                for (auto& c:contexts) if (c.cost+d>=3)
                    for (auto m:keep) again|=offer(here,applyMap(c.bridge,m));
            }
            for (auto m:here) insist(containsAny(mirror(m),here),"reflection of demands");
        }
        insist(demands[2].size()==199&&demands[3].size()==122&&demands[4].size()==65,
               "inverse context test");
        for (auto m:k3) insist(accepted(m,3),"nonadmissible triangle");
        cout<<"Single-child requirements 199 122 65"<<endl;
    }
};


// Combinatorial surface data. Site numbers follow a sweep along the
// upper and middle rows. The actual edge incidences determine all routes.
constexpr int maxSites=64,maxEdges=180,maxActive=60;
using Face=array<int,3>;
using Rim=array<int,6>;
Port side(int a,int b) {return minmax(a,b);}
struct Disk {
    int count=0;
    int site() {return count++;}
    int p=site(),h=site(),x=-1,y=-1;
    int g=site(),r=site();
    const int firstGreen=g,firstRed=r;
    vector<Face> faces;
    set<int> uncertain;
    set<int> locked,convex;
    Rim hole{};
    bool hasHole=false;

    void add(int u,int v,int w,bool protect=false) {
        if (protect) {
            locked.insert(int(faces.size()));
            uncertain.insert({u,v,w});
        }
        faces.push_back({u,v,w});
    }
    void column(bool protect=false) {
        int a=g;
        g=site();
        add(p,a,g,protect);
        add(r,a,g,protect);
    }
    void step(int center,bool protect=false) {
        int s=r;
        r=site();
        add(g,s,r,protect);
        add(center,s,r,protect);
    }
    void series(int center,int n,int lock) {
        for (int j=0;j<n;++j) {
            bool protect=(j>=lock && j<lock+3);
            if (j) column(protect);
            step(center,protect);
        }
    }
    static Rim border(int p,int a,int u,int c,int v,int b) {
        return {p,a,u,c,v,b};
    }
    Rim rim()const {return border(p,firstGreen,firstRed,h,r,g);}
    void secret(int center) {
        insist(!hasHole,"only one cutout");
        int v=r,b=g;
        g=site();r=site();
        hole=border(p,b,v,center,r,g);
        uncertain.insert(hole.begin(),hole.end());
        hasHole=true;
    }
    void expression(int center,const string& word,size_t& at) {
        // Parentheses expose a child on a bridge. Digits are pure words
        // of that many stations, '*' leaves a six-sided piece unexpanded.
        while (at<word.size()) {
            char c=word[at++];
            if (c=='*') secret(center);
            else if (c=='J') step(center);
            else if (c=='P') column();
            else if (c=='(') {
                int child=site();
                add(center,r,child);
                expression(child,word,at);
                add(center,r,child);
            } else if (c==')') return;
            else if ('2'<=c && c<='9') series(center,c-'0',c>='7'?2:100);
            else throw runtime_error("unknown symbol");
        }
    }
    Disk(int n,int flags,const string& word) {
        x=site(); y=site();
        add(h,x,y);add(h,x,r);
        if (flags&1) column();
        series(x,n,n>=7?2:100);
        add(x,y,r);
        if (flags&2) column();
        size_t at=0;
        expression(y,word,at);
        insist(at==word.size(),"trailing symbols");
        if (flags&4) column();
        add(y,h,r);
    }
    explicit Disk(int n,bool strip=false,bool exposed=false) {
        if (strip) {
            series(h,n,n>=9?4:100);
            if (exposed) convex={h};
        } else {
            x=site();
            add(h,x,r);
            series(x,n,n>=10?4:100);
            add(h,x,r);
        }
    }
};

// Color every vertex with a zero or a one. When a triangle is not
// monochromatic, join its two bichromatic sides. Maintaining components
// incrementally rejects a closed path immediately.
struct Partition {
    int parent[maxEdges],history[maxEdges],saved[maxEdges],depth=0;
    Partition() {fill_n(parent,maxEdges,-1);}
    int root(int u)const {while (parent[u]>=0) u=parent[u];return u;}
    bool join(int u,int v) {
        u=root(u);v=root(v);
        if (u==v) return false;
        if (parent[u]>parent[v]) swap(u,v);
        history[depth]=v;saved[depth++]=parent[v];
        parent[u]+=parent[v];parent[v]=u;
        return true;
    }
    void back(int mark) {
        while (depth>mark) {
            int v=history[--depth];
            parent[parent[v]]-=saved[depth];
            parent[v]=saved[depth];
        }
    }
};
struct Arc {int a,b; Mask faces;};
struct Edge {
    int u,v;
    vector<int> cells;
};
struct Ends {
    int slots[6];
};
struct Turn {
    int vertex[3];
    int a,b,c;
    int position;
};
struct Spokes {
    int v;
    Mask incident;
    array<int,5> side;
    Mask gaps[maxActive]{};
};
struct Survey {
    int count,N=0;
    Ends outside{},hole{};
    bool hasHole;
    vector<Edge> sides;
    Mask forbidden[maxActive]{};
    vector<Spokes> stars;
    vector<Turn> turns[maxSites];
    vector<Arc> tests;
    int outgoing[maxSites]{};
    bool rim[maxSites]{},convex[maxSites]{};
    int color[maxSites]{};
    vector<int> active;
    Partition parts;
    Mask raw=0,solo[maxActive]{},pairable[maxActive][maxActive]{};
    Mask incompatible[51]{};
    int cutoff=2;
    // Each subset of bichromatic boundary edges has at most five
    // noncrossing complete pairings on that subset.
    struct Option {
        int n;
        int ports[6];
    };
    vector<Option> holePatterns[64];
    array<Mask,1<<18> const* codes;
    unordered_map<Mask,bool> memo;

    static const array<Mask,1<<18>& indexed() {
        static const auto data=[](){
            static array<Mask,1<<18> a;
            for (int i=1;i<=50;++i) {
                int key=0;const auto& w=six[i];
                for (size_t j=0;j<w.size();j+=2)
                    key|=(w[j+1]-'0'+1)<<(3*(w[j]-'0'));
                a[key]=bit(i);
            }
            return a;
        }();
        return data;
    }
    int edgeNumber(int u,int v) {
        auto [a,b]=side(u,v);
        for (int i=0;i<int(sides.size());++i)
            if (a==sides[i].u && b==sides[i].v) return i;
        sides.push_back({a,b,{}});
        return int(sides.size())-1;
    }
    void boundary(Rim v,Ends& dst) {
        int slots[6]={0,1,2,5,4,3};
        for (int i=0;i<6;++i) {
            int e=edgeNumber(v[i],v[(i+1)%6]);
            dst.slots[slots[i]]=e;
            sides[e].cells.push_back(-1);
        }
    }


    Survey(const Disk& d,Mask secret=0,int limit=2)
        : count(d.count),hasHole(d.hasHole),cutoff(limit),codes(&indexed()) {
        insist(count<=maxSites,"site capacity");
        boundary(d.rim(),outside);
        for (int v:d.rim()) rim[v]=true;
        for (int v:d.convex) convex[v]=true;
        insist(hasHole==(secret!=0),"supply exactly one table per cutout");
        if (hasHole) {
            boundary(d.hole,hole);
            for (;secret;secret&=secret-1) {
                const auto& w=six[first(secret)];
                Option pattern{};pattern.n=int(w.size());
                int key=0;
                for (int i=0;i<pattern.n;++i) {
                    int j=w[i]-'0';
                    key|=1<<j;
                    pattern.ports[i]=hole.slots[j];
                }
                holePatterns[key].push_back(pattern);
            }
        }

        int degree[maxSites]{};
        Mask faces[maxSites]{};
        for (int i=0;i<int(d.faces.size());++i) {
            int id=d.locked.count(i)?-1:N++;
            insist(N<=maxActive,"exposed face capacity");
            if (id>=0) active.push_back(i);
            auto [u,v,w]=d.faces[i];
            int a=edgeNumber(u,v),b=edgeNumber(v,w),c=edgeNumber(w,u);
            for (int e:{a,b,c}) sides[e].cells.push_back(id);
            for (int t:{u,v,w}) {
                ++degree[t];
                if (id>=0) faces[t]|=bit(id);
            }
            turns[max({u,v,w})].push_back(Turn{{u,v,w},a,b,c,id});
        }
        insist(sides.size()<maxEdges,"edge capacity");
        for (const auto& e:sides) {
            insist(e.cells.size()==2,"one-sided or repeated edge in disk");
            int i=e.cells.front(),j=e.cells.back();
            if (i>=0 && j>=0) {
                tests.push_back({e.u,e.v,bit(i)|bit(j)});
                forbidden[i]|=bit(j); forbidden[j]|=bit(i);
            }
        }
        for (int v=0;v<d.count;++v) {
            bool known=!rim[v]&&!d.uncertain.count(v);
            insist(!known || degree[v]>=5,"small intact interior star");
            outgoing[v]=known?degree[v]-3:100;
            if (known && degree[v]==5) {
                Spokes s{v,faces[v],{}};
                int k=0;
                for (size_t j=0;j<sides.size();++j) {
                    if (sides[j].u==v || sides[j].v==v) {
                        insist(k<5,"too many spokes");
                        s.side[k++]=int(j);
                    }
                }
                insist(k==5,"degree and spokes disagree");
                stars.push_back(s);
            }
        }
        enumerate(1,0,0);
        for (auto& s:stars) for (Mask a=s.incident;a;a&=a-1) {
            int i=first(a);
            for (Mask b=s.incident&forbidden[i];b;b&=b-1)
                for (Mask req=s.gaps[i];req;req&=req-1)
                    incompatible[first(req)]|=s.gaps[first(b)];
        }
    }

    int changes(int e)const {return color[sides[e].u]^color[sides[e].v];}
    void finish(Mask omitted,int num) {
        int component[6],used=0,key=0;
        for (int i=0;i<6;++i) if (changes(outside.slots[i])) {
            used|=1<<i;component[i]=parts.root(outside.slots[i]);
        }
        if (!used) return;
        while (used) {
            int i=first(used);used^=1<<i;
            int j=i+1;
            while (j<6 && (!(used&(1<<j)) || component[i]!=component[j])) ++j;
            if (j==6) throw runtime_error("unpaired endpoint");
            used^=1<<j;
            key|=(j+1)<<(3*i);
        }
        Mask m=(*codes)[key];
        if (!m) throw runtime_error("nonplanar pair");
        if (num==0) {raw|=m;return;}
        int i=first(omitted);
        if (num==1) {
            solo[i]|=m;
            for (auto& s:stars) if (omitted&s.incident) {
                int links=0;
                for (int e:s.side) links+=changes(e);
                if (links==3) s.gaps[i]|=m;
            }
        } else {
            int j=first(omitted&(omitted-1));
            pairable[i][j]|=m;
        }
    }
    void enumerate(int v,Mask omitted,int num) {
        int mark=parts.depth;
        if (v==count) {
            if (!hasHole) {finish(omitted,num);return;}
            int key=0;
            for (int i=0;i<6;++i) if (changes(hole.slots[i])) key|=1<<i;
            for (const auto& option:holePatterns[key]) {
                bool ok=true;
                for (int i=0;i<option.n;i+=2)
                    if (!parts.join(option.ports[i],option.ports[i+1])) {ok=false;break;}
                if (ok) finish(omitted,num);
                parts.back(mark);
            }
            return;
        }
        for (color[v]=0;color[v]<2;++color[v]) {
            Mask gaps=omitted;
            int total=num;
            bool ok=true;
            for (const Turn& t:turns[v]) {
                int u=color[t.vertex[0]],w=color[t.vertex[1]],z=color[t.vertex[2]];
                if (u==w && w==z) {
                    int i=t.position;
                    if (i<0 || total==cutoff || (forbidden[i] & gaps)) {ok=false;break;}
                    gaps|=bit(i);++total;
                } else if (!parts.join(u!=w?t.a:t.c,w!=z?t.b:t.c)) {
                    ok=false;break;
                }
            }
            if (ok) enumerate(v+1,gaps,total);
            parts.back(mark);
        }
    }


    // A local state chooses the zero, one or two neighbors whose edges
    // are directed IN to a site. Solve the resulting exact-cover problem
    // on edges with an additional quota on nonempty boundary states.
    bool orient(Mask omitted) {
        auto at=memo.find(omitted);
        if (at!=memo.end()) return at->second;
        Mask need[maxSites]{},chosen[maxSites]{},sites=0;
        vector<Mask> options[maxSites];
        for (auto& e:tests) if (omitted&e.faces) {
            need[e.a]|=bit(e.b); need[e.b]|=bit(e.a);
            sites|=bit(e.a)|bit(e.b);
        }
        auto search=[&](auto&& self,Mask rest,int quota)->bool {
            if (!rest) return true;
            int minSize=999,best=-1;
            Mask known=0;
            for (Mask x=rest;x;x&=x-1) {
                int v=first(x),n=0;
                Mask old=need[v]&~rest;
                for (Mask a:options[v]) {
                    if ((a&old)!=chosen[v]) continue;
                    if (quota==0 && rim[v] && a) continue;
                    ++n;
                    if (n>=minSize) break;
                }
                if (!n) return false;
                if (n<minSize) {best=v;minSize=n;known=old;}
            }
            Mask later=need[best]&rest;
            for (Mask a:options[best]) {
                if ((a&known)!=chosen[best]) continue;
                int cost=(rim[best] && a)?1:0;
                if (cost>quota) continue;
                for (Mask u=later&~a;u;u&=u-1) chosen[first(u)]|=bit(best);
                if (self(self,rest^bit(best),quota-cost)) return true;
                for (Mask u=later&~a;u;u&=u-1) chosen[first(u)]^=bit(best);
            }
            return false;
        };
        for (Mask s=sites;s;s&=s-1) {
            int v=first(s);
            int least=sizeOf(need[v])-outgoing[v];
            if (least>2) return memo[omitted]=false;
            if (least<=0) options[v].push_back(0);
            if (!convex[v]&&least<=1) for (Mask u=need[v];u;u&=u-1) options[v].push_back(bit(first(u)));
        }
        for (int i=0;i<N;++i) {
            Mask vertices=0;
            for (auto& e:tests) if (e.faces&bit(i)) vertices|=bit(e.a)|bit(e.b);
            if (sizeOf(vertices)!=3) continue;
            for (Mask u=vertices&sites;u;u&=u-1) {
                int v=first(u);
                Mask pair=vertices^bit(v);
                if (!convex[v]&&below(pair,need[v])) options[v].push_back(pair);
            }
        }
        return memo[omitted]=search(search,sites,3);
    }

    bool gapsFail(Mask lost)const {
        for (Mask q=lost;q;q&=q-1) if (incompatible[first(q)]&lost) return true;
        return false;
    }
    Mask needed(Mask lost)const {
        Mask m=0;
        for (int i=0;i<N;++i) if (lost&solo[i]) m|=bit(i);
        return m;
    }
    bool hit(Mask lost) {
        vector<Mask> alternatives;
        Mask forced=needed(lost);
        for (int i=0;i<N;++i) if (!(forced&bit(i)))
            for (int j=i+1;j<N;++j)
                if (!(forced&bit(j))&&(pairable[i][j]&lost))
                    alternatives.push_back(bit(i)|bit(j));
        auto recurse=[&](auto&& self,Mask used)->bool {
            if (!orient(used)) return false;
            for (Mask p:alternatives) if (!(used&p))
                return self(self,used|bit(first(p))) || self(self,used|(p&(p-1)));
            return true;
        };
        return recurse(recurse,forced);
    }
    // 0 ordinary, 1 five-sector rule, 2 one omission, 3 double, 4 unresolved.
    int method(Mask target) {
        if (raw&target) return 0;
        if (gapsFail(target)) return 1;
        if (!orient(needed(target))) return 2;
        if (!hit(target)) return 3;
        return 4;
    }
    // Enumerate the sets of simultaneous losses maximal under inclusion.
    Family minima(Mask extra,bool useGap) {
        Family guaranteed;
        Mask open=0;
        for (Mask s=whole&~(raw|extra);s;s&=s-1) {
            Mask r=bit(first(s));
            if ((!useGap||!gapsFail(r)) && hit(r)) open|=r;
        }
        // Use a maximal-loss antichain by recording its complementary tables.
        auto recurse=[&](auto&& self,Mask lost,Mask future)->void {
            if (containsAny(whole^(lost|future),guaranteed)) return;
            if (!future) {offer(guaranteed,whole^lost);return;}
            int i=first(future);
            future^=bit(i);
            if (hit(lost|bit(i))) {
                Mask avoid=useGap?incompatible[i]:0;
                self(self,lost|bit(i),future&~avoid);
            }
            self(self,lost,future);
        };
        recurse(recurse,0,open);
        return guaranteed;
    }
};


void checkForest(const Algebra& a) {
    set<Mask> universe;
    vector<Mask> larger;
    for (int n=3;n<=12;++n) {
        Survey z{Disk(n)};
        insist(z.raw==applyMap(a.bridge,a.pure(n)),"ordinary pure bridge");
        auto profiles=z.minima(0,false);
        int sizes[]={24,11,8,6,2,2,2,6,4,1};
        insist(int(profiles.size())==sizes[n-3],"pure bridge count "+to_string(n));
        for (auto m:profiles) {
            if (n<=4) universe.insert(m);else larger.push_back(m);
            insist(containsAny(m,a.k2),"pure bridge inclusion");
        }
        if (n==3) {
            Mask target=code("0345")|code("04")|code("1324");
            insist(z.gapsFail(target),"weak bridge on three leaves");
        }
    }
    vector<Mask> visit(universe.begin(),universe.end());
    Family safe;
    for (size_t j=0;j<visit.size();++j) {
        Mask m=visit[j];
        insist(containsAny(m,a.k2),"forest table inclusion");
        if (a.accepted(m,2)) offer(safe,m);
        for (const auto& c:a.contexts) if (c.cost) {
            Mask next=applyMap(a.bridge,a.times(c.left,a.times(m,c.right)));
            if (universe.insert(next).second) visit.push_back(next);
        }
    }
    insist(visit.size()==825 && safe.size()==203,"forest closure");
    for (auto m:larger) insist(containsAny(m,safe),"long pure bridge safety");
    Mask target=code("0345")|code("04")|code("1324");
    for (auto m:safe) insist(m&target,"weak bridge on safe inputs");
    insist(target&applyMap(a.bridge,a.pure(4)),"weak bridge on four leaves");
    cout<<"Pure bridges and forest closure "<<visit.size()<<" safe minima "<<safe.size()<<endl;
}

void pureTriangles(const Algebra& a) {
    array<int,5> methods{};
    Family all;
    for (int n=2;n<=9;++n) {
        for (int m=n;m<=9;++m) for (int f=0;f<8;++f) {
            Survey z{Disk(n,f,to_string(m))};
            insist(z.raw==a.framed(a.pure(n),a.pure(m),f),"ordinary pure triangle");
            Mask exceptional=0;
            if (n==2&&m==2&&!(f&2)) {
                auto s=code("0312")|code("0345");
                if (f&1) s=a.times(a.column,s);
                if (f&4) s=a.times(s,a.column);
                exceptional=code(f&4?"0412":"0312")|code(f&1?"1345":"0345");
                insist((s&code(f&4?"0412":"0312"))&&(s&code(f&1?"1345":"0345")),
                       "terminal column shift");
            }
            for (Mask t:a.demands[3]) {
                int j=z.method(t);
                if (j==4) insist(t&exceptional,"missed pure triangle demand");
                ++methods[j];
            }
            auto profiles=z.minima(exceptional,true);
            for (auto q:profiles) for (Mask y:{q,mirror(q)}) {
                insist(containsAny(y,a.k3),"pure triangle lower bound");
                offer(all,y);
            }
        }
        cout<<"Pure triangle sweeps through "<<n<<". Distinct minima "<<all.size()<<endl;
    }
    insist(all.size()==41,"minimal pure profiles");
    cout<<"Pure methods";
    for (int t:methods) cout<<' '<<t;
    cout<<endl;
    insist(methods==array<int,5>{32871,2159,82,16,8},"pure counts");
}


struct Letter {
    Mask table;
    int cost;
    int type;  // 0 ordinary leaf, 1 child, 2 nonleaf five-port station
};
struct State {
    int weight=0,length=0,kind=0,last=0;
    auto key()const {return make_tuple(weight,length,kind,last);}
    bool operator<(const State& other)const {return key()<other.key();}
};
struct Prefix {
    vector<Letter> alphabet;
    map<State,Family> minimal;
    Family mixed;
    array<Family,4> longArms;
    const Algebra& a;
    Mask weak;
    Prefix(const Algebra& input,bool strengthen):a(input) {
        weak=code("0345")|code("04")|code("1324");
        alphabet.push_back({a.leaf,1,0});
        alphabet.push_back({a.wide,1,2});
        for (auto m:a.k2) {
            if (!strengthen || (m&weak)) alphabet.push_back({m,2,1});
            else for (Mask w=weak;w;w&=w-1) alphabet.push_back({m|bit(first(w)),2,1});
        }
        for (auto m:a.k3) alphabet.push_back({m,3,1});

        // Transpose each right factor. This only accelerates ordinary
        // multiplication. A transition always uses the actual port joins.
        vector<Map> right(alphabet.size());
        for (size_t i=0;i<alphabet.size();++i)
            for (int j=0;j<51;++j) right[i][j]=a.times(bit(j),alphabet[i].table);
        auto key=[](State old,Letter letter)->State {
            return {min(old.weight+letter.cost,4),min(old.length+1,3),
                    min(old.kind+letter.type,2),int(letter.type==0)};
        };
        vector<pair<State,Mask>> pending;
        auto save=[&](State parent,Mask profile) {
            if (offer(minimal[parent],profile)) pending.emplace_back(parent,profile);
        };
        for (auto& e:alphabet) save(key({},e),e.table);
        for (size_t k=0;k<pending.size();++k) {
            auto s=pending[k].first;
            auto m=pending[k].second;
            const auto& keep=minimal[s];
            if (find(keep.begin(),keep.end(),m)==keep.end()) continue;
            for (Mask col:{a.id,a.column}) {
                auto start=a.times(m,col);
                for (size_t i=0;i<alphabet.size();++i) {
                    auto& e=alphabet[i];
                    if (e.type==0&&s.last&&col==a.id) continue;
                    save(key(s,e),applyMap(right[i],start));
                }
            }
        }
        for (const auto& e:alphabet)
            insist(containsAny(e.table,minimal.at(key({},e))),"initial station");
        size_t tests=0,retained=0;
        for (const auto& entry:minimal) {
            State s=entry.first;
            retained+=entry.second.size();
            for (Mask m:entry.second) {
                for (Mask col:{a.id,a.column}) {
                    auto start=a.times(m,col);
                    for (size_t i=0;i<alphabet.size();++i) {
                        auto& e=alphabet[i];
                        if (e.type==0&&s.last&&col==a.id) continue;
                        Mask out=applyMap(right[i],start);
                        if (!containsAny(out,minimal.at(key(s,e)))) throw runtime_error("prefix closure");
                        ++tests;
                    }
                }
                if (s.kind==0) continue;
                if (s.weight>=2) offer(mixed,m);
                for (int t=2;t<=3;++t)
                    if (s.weight>=t&&s.length>=3) offer(longArms[t],m);
                if (!strengthen) {
                    if (s.weight>=3) {
                        Mask k=applyMap(a.bridge,m);
                        insist(containsAny(k,a.k2),"closure of child bridges");
                        insist(k&weak,"auxiliary bridge property");
                        if (s.kind==2) insist(a.accepted(k,2),"mixed bridge safety");
                    }
                    if (s.kind==2 && s.weight>=4)
                        insist(applyMap(a.close,m)==bit(20)-1,"mixed root");
                }
            }
        }
        cout<<(strengthen?"Strengthened":"Ordinary")<<" prefix invariant: "
            <<retained<<" minima, "<<tests<<" extensions and "
            <<mixed.size()<<" arm profiles"<<endl;
    }
};

struct TriangleRule {
    const Algebra& a;
    const Prefix& p;
    using Defect=tuple<int,int,Mask,Mask>;
    vector<Defect> missing;
    set<Mask> checked;
    explicit TriangleRule(const Algebra& input,const Prefix& prefix):a(input),p(prefix) {}

    // A subset achieving all demand tests has to contain a certified
    // child table, even if the additional matches use different fillings.
    void augment(Mask value) {
        if (!checked.insert(value).second || containsAny(value,a.k3)) return;
        for (Mask w:a.demands[3]) if (!(w&value)) {
            for (;w;w&=w-1) augment(value|bit(first(w)));
            return;
        }
        throw runtime_error("uncertified admissible triangle");
    }
    void pairs() {
        Family left,right;
        for (Mask m:p.mixed) for (auto i:{a.id,a.column}) {
            auto z=a.times(i,m);
            offer(left,z);
            for (auto j:{a.id,a.column}) offer(right,a.times(z,j));
        }
        set<Mask> both;
        for (Mask n:right) {
            Map row{};
            for (int i=0;i<51;++i) row[i]=a.block(bit(i),n);
            for (Mask m:left) both.insert(applyMap(row,m));
        }
        for (Mask y:both) {
            insist(a.accepted(y,3),"two opaque arms");
            augment(y);
        }
        for (Mask m:p.mixed) for (int n=2;n<=5;++n) for (int f=0;f<8;++f) {
            Mask y=a.framed(a.pure(n),m,f);
            if (!a.accepted(y,3)) missing.emplace_back(n,f,m,y);
            augment(y);
        }
        cout<<"Both mixed: "<<left.size()<<" by "<<right.size()
            <<", distinct outputs "<<both.size()<<". One pure arm: "
            <<missing.size()<<" probes"<<endl;
        insist(left.size()==877 && right.size()==1075 && both.size()==22,
               "compressed pair census");
        insist(missing.size()==424,"probe count");
    }
};


struct Deeper {
    const Algebra& a;
    const Prefix& p;
    set<tuple<int,Mask,string,bool>> cases;
    array<size_t,5> tally{};
    int deepest=0;

    static string replaceOne(string s,const string& y) {
        size_t at=s.find('*');
        insist(at!=string::npos && s.find('*',at+1)==string::npos,"single missing station");
        s.replace(at,1,y);
        return s;
    }
    Mask expression(const string& w,Mask m,size_t& next)const {
        Mask z=a.id;
        while (next<w.size()) {
            char ch=w[next++];
            if (ch=='J') z=a.times(z,a.leaf);
            else if (ch=='P') z=a.times(z,a.column);
            else if (ch=='*') z=a.times(z,m);
            else if (ch=='(') z=a.times(z,applyMap(a.bridge,expression(w,m,next)));
            else if (ch==')') return z;
            else z=a.times(z,a.pure(ch-'0'));
        }
        return z;
    }

    bool verify(int f,Mask demand,const string& w,Mask table) {
        Survey d(Disk(2,f,w),table);
        size_t at=0;
        insist(d.raw==a.framed(a.pure(2),expression(w,table,at),f),"nested disk join");
        int k=d.method(demand);
        if (k==4) return false;
        ++tally[k];
        return true;
    }
    void resolve(int f,Mask demand,const string& shape,bool initial,int depth) {
        if (!cases.emplace(f,demand,shape,initial).second) return;
        deepest=max(deepest,depth);
        insist(depth<=5,"unverified recursive continuation");
        Mask goal=0;
        for (int i=1;i<51;++i) {
            size_t next=0;
            if (a.framed(a.pure(2),expression(shape,bit(i),next),f)&demand)
                goal|=bit(i);
        }
        int need=initial?2:3;
        if (!initial) {
            for (int n=3;n<=9;++n) {
                auto concrete=replaceOne(shape,to_string(n));
                insist(verify(f,demand,concrete,0),"pure bridge exposed inside triangle");
            }
        }
        // Initial is a nonpure arm. Behind a bridge we also allow pure
        // words, handled above by the period test. For at least three
        // letters check inclusion-minimal tables at fixed length class.
        for (auto m:p.longArms[need]) insist(goal&m,"long mixed word at a cutout");

        auto expose=[&](const Letter& secret,const string& sub) {
            auto w=replaceOne(shape,sub);
            if (verify(f,demand,w,secret.table)) return;
            insist(secret.cost==2,"outstanding short word is not a bridge");
            resolve(f,demand,replaceOne(w,"(*)"),false,depth+1);
        };
        for (auto s:p.alphabet) {
            if (s.type!=0 && s.cost>=need && !(goal&s.table)) expose(s,"*");
            for (auto col:{a.id,a.column}) {
                Mask fixed=a.times(s.table,col);
                Mask compatible=0;
                for (int i=1;i<51;++i)
                    if (a.times(fixed,bit(i))&goal) compatible|=bit(i);
                for (auto t:p.alphabet) {
                    if ((s.type==0 && t.type==0) || s.cost+t.cost<need ||
                        (t.table&compatible)) continue;
                    insist((s.type==0)!=(t.type==0),"both stations opaque");
                    string sub=(s.type==0?"J":"*");
                    if (col==a.column) sub+='P';
                    sub+=(t.type==0?'J':'*');
                    expose(s.type==0?t:s,sub);
                }
            }
        }
    }
    void run(const vector<TriangleRule::Defect>& probes) {
        int slots=0;
        set<pair<int,Mask>> missed;
        array<size_t,5> primary{};
        for (auto [n,f,m,y]:probes) {
            for (int k=n;k<=(n==2?2:9);k+=3) {
                Survey d(Disk(k,f,string("*")),m);
                insist(y==d.raw,"raw result of a cutout");
                ++slots;
                for (Mask t:a.demands[3]) {
                    int method=d.method(t);
                    ++primary[method];
                    if (method==4) {
                        insist(k==2,"length of unresolved pure side");
                        missed.emplace(f,t);
                    }
                }
            }
        }
        cout<<"A single opaque arm: "<<slots<<" lengths and flag combinations. Methods";
        for (auto n:primary) cout<<' '<<n;
        cout<<endl;
        insist(primary==array<size_t,5>{82141,663,104,0,52} && slots==680 &&
               missed.size()==12,"unresolved demand count");
        for (auto [f,goal]:missed) resolve(f,goal,"*",true,0);
        cout<<"Further exposure: "<<cases.size()<<" shapes, depth "<<deepest<<". Methods";
        for (auto n:tally) cout<<' '<<n;
        cout<<endl;
        insist(cases.size()==34 && deepest==2 &&
               tally==array<size_t,5>{70,170,46,0,0},"depth of obligation tree");
    }
};

void openings(const Algebra& a) {
    vector<Mask> front{a.id},back{a.id};
    for (int n=0;n<5;++n) {
        front.push_back(a.times(front.back(),a.times(a.column,a.leaf)));
        back.push_back(a.times(back.back(),a.times(a.leaf,a.column)));
    }
    map<int,int> bridges,triangles;
    auto pairs=[&](Mask w) {return sizeOf(applyMap(a.cap,w));};
    for (int i=0;i<=5;++i) {
        if (i) insist(pairs(a.times(front[i],a.column))>0,"isolated red opening");
        for (int j=0;j<=5;++j) for (Mask x:{a.id,a.column})
            for (Mask y:{a.id,a.column}) {
                Mask l=a.times(front[i],x),r=a.times(y,back[j]);
                auto trial=[&](Mask m) {return pairs(a.times(l,a.times(m,r)));};
                if (i+j>0) {
                    ++bridges[trial(a.wide)];
                    for (auto m:a.k2) ++bridges[trial(m)];
                }
                for (auto m:a.k3) ++triangles[trial(m)];
            }
    }
    insist(bridges==map<int,int>{{7,2},{8,20},{9,302},{10,39856}},"bridge end pairs");
    insist(triangles==map<int,int>{{8,8},{9,56},{10,17360}},"triangle end pairs");
    cout<<"Capped red openings 40180 + 17424 and five isolated"<<endl;
}


// Distinct symbols stand for distinct vertices. Decimal digits are red,
// A,B,C are green, h,x,y are blue, q the actual cone apex.
Mask names(string s) {
    Mask m=0;
    for (char c:s) {
        int k=int(string("01234ABCpqxyhijklrd").find(c));
        if (k<0 || k>25 || (m&bit(k))) throw runtime_error("bad simplex label");
        m|=bit(k);
    }
    return m;
}
using Cells=set<Mask>;
Cells boundaryOf(const Cells& cells) {
    map<Mask,int> count;
    for (auto t:cells) {
        insist(sizeOf(t)==4,"invalid tetrahedron");
        for (auto s=t;s;s&=s-1) ++count[t^bit(first(s))];
    }
    Cells border;
    for (auto [f,n]:count) {
        insist(n==1 || n==2,"facet multiplicity");
        if (n==1) border.insert(f);
    }
    return border;
}
Cells replacePart(Cells& mesh,const Words& before,const Words& after) {
    Cells old,newPart;
    for (const auto& s:before) {
        Mask t=names(s);
        insist(mesh.erase(t)==1,"triangle in previous filling");
        old.insert(t);
    }
    for (const auto& s:after) {
        Mask t=names(s);
        insist(mesh.insert(t).second,"repeated new cell");
        newPart.insert(t);
    }
    insist(boundaryOf(old)==boundaryOf(newPart),"unchanged interface");
    return newPart;
}

void path(Cells& remaining,const Family& order,Mask begin,Mask end) {
    insist(below(begin,order.front()) && below(end,order.back()),"prescribed port");
    Mask prev=0;
    for (auto cell:order) {
        insist(!prev || sizeOf(cell&prev)==3,"whole triangular transition");
        insist(remaining.erase(cell)==1,"repeated or missing cell");
        prev=cell;
    }
}
void alignment() {
    // A,B,C are g_0,g_1,g_2 respectively.
    Words faces={"hx0","01A","x01","pAB","1AB","12B","x12","xy2",
                 "23B","y23","pBC","3BC","34C","y34","hy4","hxy"};
    auto cone=[&](int i){return names("q"+faces.at(i));};
    auto cells=[&](vector<int> v) {
        Family z;
        for (int i:v) z.push_back(cone(i));
        return z;
    };
    Cells old;
    for (int i=0;i<16;++i) old.insert(cone(i));
    auto target=[](Cells mesh,const Family& top,const Family& bottom) {
        path(mesh,top,names("qpA"),names("qpC"));
        path(mesh,bottom,names("qA0"),names("q0h"));
        insist(mesh.empty(),"aligned proof has leftover cells");
    };
    const vector<tuple<int,vector<int>,vector<int>>> omit={
        {9,{3,10},{1,4,5,8,11,12,13,14,15,7,6,2,0}},
        {6,{3,4,5,8,9,7,15,14,13,12,11,10},{1,2,0}},
        {2,{3,10},{1,4,5,6,7,9,8,11,12,13,14,15,0}},
        {14,{3,4,5,8,9,13,12,11,10},{1,2,6,7,15,0}},
        {12,{3,4,5,6,7,15,14,13,9,8,11,10},{1,2,0}}
    };
    Mask blocked=0;
    for (auto [gap,a,b]:omit) {
        Cells partial=old;
        blocked|=bit(gap);
        partial.erase(cone(gap));
        target(partial,cells(a),cells(b));
    }
    for (char d:string("y3")) {
        string order=(d=='y'?"hx234":"2BC4y");
        int uncovered=0;
        for (int j=0;j<5;++j) {
            Mask spoke=names(string{d,order[j]});
            int degree=0;
            Mask owners=0;
            for (int i=0;i<16;++i)
                if (below(spoke,cone(i))) {owners|=bit(i);++degree;}
            insist(degree==2,"intact degree-five wheel");
            if (!(owners&blocked)) uncovered|=1<<j;
        }
        insist(uncovered==2,"unique remaining spoke");
        Mask a=names(string{d,order[2],order[3]});
        Mask b=names(string{d,order[4],order[0]});
        insist(below(a,cone(9))||below(b,cone(9)),"gap at prescribed sector");
    }
    for (bool x0:{false,true}) for (bool y0:{false,true}) {
        Cells mesh=old;
        replacePart(mesh,{"qxy2","qhxy"},{"xyh2","qxh2","qyh2"});
        string a=x0?"0h2":"1h2",b=x0?"012":"01h";
        replacePart(mesh,{"qx01","qx12","qx0h","qxh2"},{"q"+a,"x"+a,"q"+b,"x"+b});
        Family right;
        if (y0) {
            replacePart(mesh,{"qy23","qy34","qyh4","qyh2"},
                        {"qh23","qh34","yh23","yh34"});
            right={names("qh23"),cone(8),cone(11),cone(12),names("qh34"),
                   names("yh34"),names("yh23"),names("xyh2")};
        } else {
            replacePart(mesh,{"qy23","qy34","qyh4","qyh2"},
                        {"qh24","q234","yh24","y234"});
            replacePart(mesh,{"q23B","q3BC"},{"q2BC","32BC","q23C"});
            replacePart(mesh,{"q234","q34C","q23C"},{"q24C","324C"});
            right={names("qh24"),names("q4C2"),names("q2CB"),names("32CB"),
                   names("34C2"),names("y423"),names("yh24"),names("xyh2")};
        }
        insist(boundaryOf(old)==boundaryOf(mesh),"external triangular faces");
        right.insert(right.begin(),names("q"+a));
        for (auto t:{"x"+a,"x"+b,"q"+b}) right.push_back(names(t));
        if (x0) reverse(right.begin(),right.end());
        auto lower=cells({1,4,5});
        lower.insert(lower.end(),right.begin(),right.end());
        target(mesh,cells({3,10}),lower);
    }
    cout<<"Exceptional case: five omission orders and four pairs of diagonals"<<endl;
}


void wheelOrders() {
    // Only incidence is checked here. In particular a lower cell is
    // dropped only in the flat cases specified in the five-sector proof.
    int checked=0;
    auto verify=[&](const Words& labels,bool opposite) {
        Family row;
        Cells mesh;
        for (const auto& w:labels) if (!w.empty()) {
            row.push_back(names(w));
            insist(mesh.insert(row.back()).second,"duplicate wheel cell");
        }
        Cells outside;
        for (auto t:boundaryOf(mesh)) if (t&names("q")) outside.insert(t);
        insist(outside==Cells{names("qij"),names("qjk"),names("qkl"),
                              names("qlr"),names("qri")},"wheel ports");
        if (opposite) path(mesh,row,names("qkl"),names("qri"));
        else {
            auto copy=mesh;
            path(copy,row,names("qij"),names("qlr"));
            path(mesh,row,names("qjk"),names("qlr"));
        }
        insist(mesh.empty(),"incomplete wheel order");
        ++checked;
    };
    verify({"qikl","qijk","dijk","dikl","dilr","qilr"},true);
    verify({"qijk","qikl","dikl","dilr","qilr"},false);
    verify({"qijk","dijk","dikl","qikl","qdil","qdri","qdlr"},false);
    for (string b:{"","dikl"})
        verify({"qijk","qikl",b,"qdil","qdri","qdlr"},false);
    for (string a:{"","dijk"}) for (string c:{"","dilr"})
        verify({"qijk",a,"qdik","qdkl","qdil",c,"qilr"},false);
    insist(checked==9,"wheel orders checked");
    cout<<"Nine five-sector orders preserve all five lateral faces"<<endl;
}


using Recipe=vector<pair<string,Words>>;
struct Apertures {
    const Algebra& a;
    const Prefix& stable;
    Family core[5],enhanced;
    explicit Apertures(const Algebra& algebra,const Prefix& prefix):a(algebra),stable(prefix) {
        int sizes[]={21,22,28,33,34,34,31,33,34};
        for (const auto& [s,row]:stable.minimal) if (s.kind)
            for (int t=2;t<=s.weight;++t) for (auto m:row) offer(core[t],m);
        enhanced=core[2];
        offer(core[2],a.pure(2));
        offer(enhanced,a.pure(2));
        for (int n=3;n<=11;++n) {
            Survey d(Disk(n,true),0,1);
            insist(d.raw==a.pure(n),"open strip table");
            Mask ordinary=d.raw;
            for (int i=1;i<=50;++i) if (!d.orient(d.needed(bit(i)))) ordinary|=bit(i);
            insist(sizeOf(ordinary)==sizes[n-3],"uncapped forest strip");
            for (int t=2;t<=4 && t<=n;++t) offer(core[t],ordinary);
            if (n<=4) {
                // Only the center, on the boundary of the projection,
                // is constrained to receive no arrows.
                Survey s(Disk(n,true,true),0,1);
                Mask newWords=n==3?code("031245"):code("0412")|code("1345");
                for (Mask z=newWords;z;z&=z-1)
                    insist(!s.orient(s.needed(bit(first(z)))),"extra convex-center action");
                ordinary|=newWords;
            }
            offer(enhanced,ordinary);
        }
    }
    Family frame(const Family& initial,bool both)const {
        Family reply;
        for (auto x:initial) for (auto y:{x,a.times(a.column,x)}) {
            offer(reply,y);
            if (both) offer(reply,a.times(y,a.column));
        }
        return reply;
    }
    static int turns(const Recipe& pieces) {
        int out=0;
        glue(3,pieces,[&](const string& s){
            auto q=find(tri.begin(),tri.end(),s);
            if (q==tri.end()) throw runtime_error("incorrect aperture result");
            out|=1<<int(q-tri.begin());
        });
        return out;
    }
    static Words words(Mask m) {
        Words w;
        for (;m;m&=m-1) w.push_back(six[first(m)]);
        return w;
    }

    void prior()const {
        Words full=planar("0231"); full.erase(full.begin());
        const Words x[2]={{"","01","23","0123"},{"02","03","12","13","0123"}};
        const Words tooth={"23","24","34","0123","0124","0134"};
        for (const auto& u:x) {
            set<string> four;
            glue(4,{{"AULV",u},{"UBVDR",five},{"LRC",tri}},
                 [&](const auto& w){four.insert(w);});
            insist(Words(four.begin(),four.end())==full,"long four-port patch");
            for (const auto& v:x) {
                insist(turns({{"uaAx",u},{"abxyC",five},{"buyB",v}})==7,
                       "opening with one green");
                for (const auto& w:x)
                    insist(turns({{"xyzwA",five},{"yuwh",u},{"uvhlB",tooth},
                                  {"vrlf",v},{"rnfkC",tooth},{"nxkz",w}})==7,
                           "all-red triangle");
            }
        }
        for (string labels:{"ABxy","xyAB"})
            insist(turns({{labels,full},{"xyC",tri}})==7,"opening at a green edge");
        auto b=frame(core[4],true),d=frame(core[3],true);
        insist(b.size()==191&&core[3].size()==385&&d.size()==352,"aperture sizes");
        for (Mask m:b)
            insist(turns({{"uvBxyC",words(m)},{"uxvyA",tooth}})==7,"single blue vertex");
        array<Map,3> links{};
        for (int i=1;i<=50;++i) for (int j=1;j<=50;++j) {
            int m=turns({{"xyAvzi",{six[i]}},{"vzjxyB",{six[j]}},{"ijC",tri}});
            for (int s=0;s<3;++s) if (m&(1<<s)) links[s][i]|=bit(j);
        }
        for (const Map& link:links) for (auto m:core[3]) {
            Mask request=applyMap(link,m);
            insist(meetsAll(request,d),"bridge opening");
        }
        cout<<"One blue "<<b.size()<<" and bridge "<<core[3].size()<<" by "<<d.size()<<endl;
    }

    // Regard the third matching as a variable. A pair of first and second
    // inputs must supply each turn for every admissible third table.
    void threeArms(bool central)const {
        Family b=frame(core[2],false);
        Family outer=central?b:frame(enhanced,false);
        insist(b.size()==376&&outer.size()==(central?376:382),"three-arm count");
        string a1=central?"abucdv":"abAcdu";
        string a2=central?"cdwefz":"cdvefg";
        string a3=central?"eftaby":"efhabB";
        Recipe tail=central?Recipe{{"uyA",tri},{"vwB",tri},{"ztC",tri}}:
                            Recipe{{"uvi",tri},{"ghj",tri},{"ijC",tri}};
        array<array<Map,51>,3> support{};
        for (int i=1;i<=50;++i) for (int j=1;j<=50;++j) {
            Join u;
            if (!u.add(a1,six[i]) || !u.add(a2,six[j])) continue;
            for (int k=1;k<=50;++k) {
                Join t=u;
                if (!t.add(a3,six[k])) continue;
                for (auto& r:tri) for (auto& s:tri) for (auto& v:tri) {
                    Join end=t;
                    if (!end.add(tail[0].first,r) || !end.add(tail[1].first,s) ||
                        !end.add(tail[2].first,v)) continue;
                    auto w=end.finish(3);
                    if (w=="!") continue;
                    auto q=find(tri.begin(),tri.end(),w);
                    if (q==tri.end()) throw runtime_error("bad end state");
                    support[q-tri.begin()][i][j]|=bit(k);
                }
            }
        }
        for (int s=0;s<3;++s) {
            Family requests;
            for (Mask m:b) {
                Map responses{};
                for (int i=1;i<=50;++i) responses[i]=applyMap(support[s][i],m);
                for (Mask l:outer) offer(requests,applyMap(responses,l));
            }
            for (auto q:requests) insist(meetsAll(q,outer),"triangle-block opening");
        }
        cout<<(central?"Blue center":"Blue side")<<" triples "
            <<outer.size()<<" by "<<b.size()<<" by "<<outer.size()<<endl;
    }
};


} // namespace

int main(int argc,char** argv) {
    try {
        if (argc>2) throw runtime_error("usage: ./independent [mixedbases.txt]");
        ifstream input(argc==2?argv[1]:"mixedbases.txt");
        Algebra a(input);
        wheelOrders();
        alignment();
        checkForest(a);
        Prefix p(a,false);
        openings(a);
        Apertures aperture(a,p);
        aperture.prior();
        aperture.threeArms(true);
        aperture.threeArms(false);
        TriangleRule closure(a,p);
        closure.pairs();
        Prefix b(a,true);
        Deeper d{a,b,{}};
        d.run(closure.missing);
        pureTriangles(a);
        cout<<"Independent checks passed."<<endl;
    } catch (const exception& e) {
        cerr<<"Failure: "<<e.what()<<endl;
        return 1;
    }
}
