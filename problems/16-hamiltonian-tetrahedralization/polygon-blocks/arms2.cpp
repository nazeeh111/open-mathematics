// Verify the pure strips and the three short arms of a quadrilateral.
// Color the actual sites and apply the angle test to all simultaneous losses.
// Compile as C++17. Read the standard output of emit.py on standard input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Word = std::string;
using Face = std::array<int,3>;
using Pair = std::pair<int,int>;
using Masks = std::vector<Mask>;

void check(bool ok, const char *msg) { if (!ok) throw std::runtime_error(msg); }
Mask bit(int i) { check(i >= 0 && i < 64, "bit index"); return Mask(1) << i; }
int size(Mask m) { return __builtin_popcountll(m); }
Pair edge(int a, int b) { return std::minmax(a,b); }
void retain(Masks& a, Mask v) {
    for (Mask m : a) if ((m & v) == m) return;
    a.erase(std::remove_if(a.begin(),a.end(),[v](Mask m){ return (m & v) == v; }),a.end());
    a.push_back(v);
}
std::map<Word,int> numbers;

struct Strip {
    std::vector<Face> triangles;
    std::map<Pair, Mask> incidence;
    std::map<Pair,int> ports;
    struct Side { int a, b; Mask adjacent; };
    std::vector<Side> tested;
    int ns, limit=2;
    Mask rim=0, protectedFaces=0, partial=0;
    std::array<int,25> degree{}, color{}, out{}, in{};
    std::array<Mask,25> first{};
    std::array<Mask,42> neighbors{};
    std::array<Masks,51> routes{};
    std::map<Mask,bool> possible;

    explicit Strip(int n) : ns(2*n+3) {
        check(2 <= n && n <= 11, "strip size");
        int p=0, x=1;
        auto green=[](int j){ return 2*j+2; };
        auto red=[](int j){ return 2*j+3; };
        auto add=[&](Face f, bool hidden) {
            Mask b=bit(int(triangles.size()));
            triangles.push_back(f);
            if (hidden) protectedFaces |= b;
            for (int j=0; j<3; ++j) {
                ++degree[f[j]];
                if (hidden) partial |= bit(f[j]);
                incidence[edge(f[j],f[(j+1)%3])] |= b;
            }
        };
        // Use odd labels for red sites. The last red site has no matching
        // green, so use the final even label instead.
        int end=ns-1;
        for (int j=0; j<n; ++j) {
            bool lock=n >= 9 && j >= 4 && j <= 6;
            int g=green(j), r=red(j), s=j+1<n ? red(j+1) : end;
            if (j) {
                add({green(j-1),g,p},lock);
                add({green(j-1),g,r},lock);
            }
            add({g,r,s},lock);
            add({r,s,x},lock);
        }
        int a=green(0), b=red(0), c=green(n-1);
        ports={{edge(p,a),0},{edge(a,b),1},{edge(b,x),2},
               {edge(p,c),3},{edge(c,end),4},{edge(end,x),5}};
        prepare();
    }

    Strip(int a, int b) : ns(16+a+b) {
        int p=0, h=1, x=2, y=3, z=4;
        auto r=[](int i){ return 5+i; };
        auto g=[](int j){ return 12+j; };
        const int blue[]={h,x,y,z,h};
        auto add=[&](Face f) {
            Mask mask=bit(int(triangles.size()));
            triangles.push_back(f);
            for (int j=0; j<3; ++j) {
                ++degree[f[j]];
                incidence[edge(f[j],f[(j+1)%3])] |= mask;
            }
        };
        int j=0;
        for (int i=0; i<=6; ++i) {
            if (i%2==0) add({blue[i/2],blue[i/2+1],r(i)});
            if (i%2==1 || (i==2 && a) || (i==4 && b)) {
                add({p,g(j),g(j+1)});
                add({r(i),g(j),g(j+1)});
                ++j;
            }
            if (i<6) {
                add({r(i),r(i+1),g(j)});
                add({r(i),r(i+1),blue[i/2+1]});
            }
        }
        add({h,x,y});
        add({h,y,z});
        check(ns==g(j)+1 && triangles.size()==std::size_t(24+2*a+2*b),"block size");
        ports={{edge(p,g(0)),0},{edge(g(0),r(0)),1},{edge(r(0),h),2},
               {edge(p,g(j)),3},{edge(g(j),r(6)),4},{edge(r(6),h),5}};
        prepare();
    }

    void quadrilateral(int a, int b, const Masks& required) {
        color.fill(-1);
        color[0]=0;
        limit=a && b ? 2 : 1;
        enumerate(0,0);
        Mask available=0;
        for (int j=1; j<=50; ++j) {
            auto& row=routes[j];
            std::sort(row.begin(),row.end(),[](Mask s,Mask t){return size(s)<size(t);});
            auto hit=[&](auto&& self, Mask bad, std::size_t i)->bool {
                while (i<row.size() && (bad&row[i])) ++i;
                if (i==row.size()) return true;
                for (Mask m=row[i]; m; m&=m-1) {
                    Mask next=bad|(m&-m);
                    if (viable(next) && self(self,next,i+1)) return true;
                }
                return false;
            };
            if (!hit(hit,0,0)) available|=bit(j);
        }
        std::size_t n=0;
        for (Mask x : required) if ((available&x)==x) ++n;
        check(n>0,"no block bound");
        std::cout << "Quadrilateral " << a << b << ", guaranteed " << size(available)
                  << ", triangle bounds " << n << ", unresolved";
        for (auto [w,j] : numbers) if (!(available&bit(j))) std::cout << ' ' << w;
        std::cout << '\n' << std::flush;
    }

    void prepare() {
        for (auto [e,j] : ports) {
            check(size(incidence[e])==1 && j>=0 && j<6,"rim port");
            rim |= bit(e.first) | bit(e.second);
        }
        for (auto [e,m] : incidence) {
            if (ports.count(e)) continue;
            check(size(m)==2,"side count");
            int i=__builtin_ctzll(m), j=__builtin_ctzll(m^bit(i));
            neighbors[i] |= bit(j);
            neighbors[j] |= bit(i);
            if (!(m & protectedFaces)) tested.push_back({e.first,e.second,m});
        }
        check(size(rim)==6 && tested.size()<=64,"disk count");
        for (int i=0; i<ns; ++i)
            check(degree[i]>0 && ((bit(i)&rim) || degree[i]>=5),"site degree");
    }

    void trace(Mask omission) {
        int n=int(triangles.size());
        int adj[48][2]{}, val[48]{};
        for (const auto& [e,m] : incidence) {
            if (color[e.first]==color[e.second]) continue;
            int a=__builtin_ctzll(m);
            Mask t=m^bit(a);
            int b=t ? __builtin_ctzll(t) : n+ports.at(e);
            check(val[a]<2 && val[b]<2,"route degree");
            adj[a][val[a]++]=b;
            adj[b][val[b]++]=a;
        }
        Mask seen=omission;
        Word w;
        for (int j=n; j<n+6; ++j) {
            if (!val[j] || (seen&bit(j))) continue;
            int a=adj[j][0], back=j;
            seen |= bit(j);
            while (a<n) {
                check(!(seen&bit(a)) && val[a]==2,"broken path");
                seen |= bit(a);
                int next=adj[a][0]==back ? adj[a][1] : adj[a][0];
                back=a;
                a=next;
            }
            seen |= bit(a);
            w.push_back(static_cast<char>('0'+j-n));
            w.push_back(static_cast<char>('0'+a-n));
        }
        if ((seen & (bit(n)-1))==bit(n)-1) {
            check(!w.empty(),"empty routing");
            retain(routes[numbers.at(w)],omission);
        }
    }

    void enumerate(int i, Mask omission) {
        if (i==int(triangles.size())) { trace(omission); return; }
        auto f=triangles[i];
        for (int v : f) if (color[v]<0) {
            for (int c : {0,1}) {
                color[v]=c;
                enumerate(i,omission);
            }
            color[v]=-1;
            return;
        }
        if (color[f[0]]==color[f[1]] && color[f[0]]==color[f[2]]) {
            if ((bit(i)&protectedFaces) || (neighbors[i]&omission) || size(omission)==limit)
                return;
            omission |= bit(i);
        }
        enumerate(i+1,omission);
    }

    bool can(const Side& s, int u, int v, int count) const {
        // u is the head of the arrow, v its tail.
        if (!(bit(v)&(partial|rim)) && out[v]>=degree[v]-3) return false;
        if (!in[u]) return !(bit(u)&rim) || count<3;
        return in[u]==1 && (s.adjacent&first[u]);
    }

    bool orient(Mask todo, int count) {
        if (!todo) return true;
        int e=-1;
        for (Mask t=todo; t; t&=t-1) {
            int j=__builtin_ctzll(t);
            const auto& s=tested[j];
            int n=int(can(s,s.a,s.b,count))+int(can(s,s.b,s.a,count));
            if (!n) return false;
            if (e<0 || n==1) e=j;
            if (n==1) break;
        }
        const auto& s=tested[e];
        for (int u : {s.a,s.b}) {
            int v=s.a+s.b-u;
            if (!can(s,u,v,count)) continue;
            int extra= !in[u] && (rim&bit(u));
            if (!in[u]) first[u]=s.adjacent;
            ++in[u];
            ++out[v];
            bool found=orient(todo^bit(e),count+extra);
            --out[v];
            --in[u];
            if (found) return true;
        }
        return false;
    }

    bool viable(Mask blocked) {
        auto [it,fresh]=possible.emplace(blocked,false);
        if (fresh) {
            Mask required=0;
            for (unsigned j=0; j<tested.size(); ++j)
                if (blocked&tested[j].adjacent) required |= bit(j);
            it->second=orient(required,0);
        }
        return it->second;
    }

    Masks lower() {
        color.fill(-1);
        color[0]=0;
        enumerate(0,0);
        // Process requests successively. A failure is represented by adding
        // enough blocked triangles to hit every alternative omission set.
        std::set<Mask> live{0};
        for (int j=1; j<=50; ++j) {
            auto choices=routes[j];
            if (std::find(choices.begin(),choices.end(),Mask(0))!=choices.end()) continue;
            std::sort(choices.begin(),choices.end(),[](Mask a,Mask b){return size(a)<size(b);});
            std::set<Mask> closure=live;
            for (Mask blocked : live) {
                auto extend=[&](auto&& self, Mask bad, std::size_t i)->void {
                    while (i<choices.size() && (bad&choices[i])) ++i;
                    if (i==choices.size()) { closure.insert(bad); return; }
                    for (Mask a=choices[i]; a; a&=a-1) {
                        Mask next=bad|(a&-a);
                        if (viable(next)) self(self,next,i+1);
                    }
                };
                extend(extend,blocked,0);
            }
            live.swap(closure);
        }
        Masks result;
        for (Mask s : live) {
            Mask available=0;
            for (int j=1; j<=50; ++j)
                for (Mask m : routes[j]) if (!(m&s)) { available|=bit(j); break; }
            retain(result,available);
        }
        return result;
    }
};
} // namespace

int main() {
    try {
        for (int i=1; i<=50; ++i) {
            Word w;
            std::cin >> w;
            check(!w.empty() && numbers.emplace(w,i).second,"port input");
        }
        Masks expected,shortRows,triangle;
        for (int n : {286,121,33}) {
            int count=0;
            std::cin >> count;
            check(count==n,"input length");
            expected.resize(n);
            for (Mask& x : expected) std::cin >> x;
            if (n==121) triangle=expected;
        }
        int count=0;
        std::cin >> count;
        check(count==5,"short input length");
        shortRows.resize(count);
        for (Mask& x : shortRows) std::cin >> x;
        std::cin >> std::ws;
        check(std::cin.eof(),"trailing input");
        for (int a : {0,1}) for (int b : {0,1})
            Strip(a,b).quadrilateral(a,b,triangle);
        auto two=Strip(2).lower();
        for (Masks *p : {&two,&shortRows}) std::sort(p->begin(),p->end());
        check(two==shortRows,"two-station tables");
        std::cout << "Length 2, minimal tables " << two.size() << '\n' << std::flush;
        Masks all;
        const int sizes[]={0,0,0,16,31,14,9,5,2,11,7,6};
        for (int n=3; n<=11; ++n) {
            auto family=Strip(n).lower();
            std::cout << "Length " << n << ", minimal tables " << family.size() << '\n' << std::flush;
            check(int(family.size())==sizes[n],"strip result");
            for (Mask x : family) retain(all,x);
        }
        for (Masks *p : {&expected,&all}) std::sort(p->begin(),p->end());
        check(all==expected,"pure table list");
        std::cout << "Both lists of 5 and 33 pure arm tables verified.\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
