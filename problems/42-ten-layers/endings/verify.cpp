// Independent finite checks for the two-layer library, C++17.
// Input lines produced by replay.py are checked against a fresh enumeration.
// Internal coordinates start at zero. A one in bit i names wire i.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Word = uint64_t;
using Gates = vector<pair<int, int>>;
using Words = vector<int>;
using Samples = vector<Word>;
constexpr int width = 18;

int bit(int i) { return 1 << i; }
Word flag(int i) { return Word(1) << i; }
int ones(int x) { return __builtin_popcount(unsigned(x)); }
int goal(int n, int x) { return bit(n) - bit(n - ones(x)); }
void demand(bool test, const char* why) {
    if (!test) throw runtime_error(why);
}
int apply_gates(int x, const Gates& row) {
    for (auto [i,j] : row) if ((x & bit(i)) && !(x & bit(j))) x ^= bit(i)|bit(j);
    return x;
}
void validate(int n, const Gates& row) {
    int used=0;
    for (auto [a,b] : row) {
        demand(0<=a && a<b && b<n, "invalid pair");
        int k=bit(a)|bit(b);
        demand(!(used & k), "wire used twice");
        used |= k;
    }
}

// Enumerate maximal last matchings directly by their binary edge masks.
// At each internal boundary, choose the number of links in the earlier row.
struct Type {
    string key;
    Gates v, f;
    array<int,width+1> capacity{};
    explicit Type(const string& code) : key(code) {
        int n = 1 + int(key.size());
        capacity[0]=capacity[n]=1;
        for (int i=1; i<n; ++i) {
            char c = code[i-1];
            if (c=='F') {
                f.emplace_back(i-1,i);
                int l = i==1 ? 0 : code[i-2]-'0';
                int r = i+1==n ? 0 : code[i]-'0';
                capacity[i] = 2+l+r+l*r;
            } else {
                if (c=='1') v.emplace_back(i-1,i);
                if (c=='2') {
                    v.emplace_back(i-2,i);
                    v.emplace_back(i-1,i+1);
                }
                capacity[i] = bit(c-'0');
            }
        }
        validate(n,v);
        validate(n,f);
    }
    bool covers(const Words& image, const array<int,width+1>& count) const {
        int n = 1 + int(key.size());
        for (int i=1; i<n; ++i) if (count[i] > capacity[i]) return false;
        // All placements of the links arise from a subset of final swaps.
        int choices=0;
        for (auto [a,b] : f) choices |= bit(a);
        for (int mask=choices;;mask=(mask-1)&choices) {
            bool ok = true;
            for (int x : image) {
                int diff = mask & (x ^ (x>>1));
                int y = x ^ (3*diff);
                if (apply_gates(apply_gates(y,v),f) != goal(n,x)) {
                    ok=false;
                    break;
                }
            }
            if (ok) return true;
            if (!mask) break;
        }
        return false;
    }
};

struct Library {
    map<string, Type> types;
    int n;
    int coarse=0, free_pair=0, reflected=0;
    explicit Library(int w) : n(w) {
        for (int m=0; m<bit(n-1); ++m) {
            if (m & (m<<1)) continue;
            int idle = (bit(n)-1) ^ (m|(m<<1));
            if (idle & (idle<<1)) continue;
            Words blocks;
            for (int i=0; i<n;) {
                int b=1+bool(m & bit(i));
                blocks.push_back(b);
                i += b;
            }
            Words links(1+blocks.size(),0);
            visit(blocks,links,1);
        }
        for (const auto& item : types) {
            string s = item.first;
            reverse(s.begin(),s.end());
            if (n!=3) demand(types.count(s), "lost reflection");
            reflected += (s==item.first);
        }
    }
    void visit(const Words& b, Words& c, int k) {
        int m=int(b.size());
        if (k<m) {
            for (int e=0; e<=min(b[k],b[k-1]-c[k-1]); ++e) {
                c[k]=e;
                visit(b,c,k+1);
            }
            return;
        }
        for (int j=1; j<m; ++j)
            if (b[j-1] > c[j-1]+c[j] && b[j] > c[j]+c[j+1]) return;
        ++coarse;
        for (int j=0; j<m; ++j) if (b[j]==2 && !c[j] && !c[j+1])
            if ((j && b[j-1]==1) || (j+1<m && b[j+1]==1)) return;
        ++free_pair;
        if (m>=2) {
            if (b[0]==2 && b[1]==1 && c[1]==1) return;
            if (n!=3 && b[m-1]==2 && b[m-2]==1 && c[m-1]==1) return;
        }
        string code;
        for (int j=0; j<m; ++j) {
            if (j) code += char('0'+c[j]);
            if (b[j]==2) code += 'F';
        }
        demand(types.emplace(code,Type(code)).second, "duplicate type");
    }
};

// Simulate all inputs in 64-word batches and reconstruct the cut image.
Words cube(int n, const Gates& prefix) {
    const int size=bit(n);
    vector<char> seen(size);
    array<Word,width> column{};
    for (int i=0; i<min(n,6); ++i)
        for (int j=0; j<64; ++j) if (j&bit(i)) column[i] |= flag(j);
    for (int offset=0; offset<size; offset+=64) {
        auto wires=column;
        for (int i=6; i<n; ++i) wires[i]=(offset & bit(i)) ? ~Word(0) : 0;
        for (auto [a,b] : prefix) {
            Word p=wires[a], q=wires[b];
            wires[a]=p&q;
            wires[b]=p|q;
        }
        for (int j=0; j<min(size,64); ++j) {
            int y=0;
            for (int i=0; i<n; ++i) y |= int((wires[i]>>j)&1) << i;
            seen[y]=1;
        }
    }
    Words result;
    for (int x=0; x<size; ++x) if (seen[x]) result.push_back(x);
    return result;
}
void matchings(int n, int free, Gates& row, vector<Gates>& result) {
    if (!free) {
        result.push_back(row);
        return;
    }
    int i=0;
    while (!(free&bit(i))) ++i;
    free ^= bit(i);
    matchings(n,free,row,result);
    for (int j=i+1; j<n; ++j) if (free&bit(j)) {
        row.emplace_back(i,j);
        matchings(n,free^bit(j),row,result);
        row.pop_back();
    }
}

vector<Word> all_images(int n) {
    Word top = n==6 ? ~Word(0) : flag(bit(n))-1;
    set<Word> visited{top};
    vector<Word> q{top};

    vector<pair<Word,int>> moves;
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        Word change=0;
        for (int y=0; y<bit(n); ++y)
            if ((y&bit(i)) && !(y&bit(j))) change|=flag(y);
        moves.emplace_back(change,bit(j)-bit(i));
    }
    for (size_t k=0; k<q.size(); ++k) for (auto [test,shift] : moves) {
        Word move=q[k]&test;
        Word next=(q[k]^move)|(move<<shift);
        if (visited.insert(next).second) q.push_back(next);
    }
    return q;
}

struct Small {
    int n;
    vector<Word> images;
    vector<Words> maps;
    Word chain=0;
    map<Word,Samples> cache;
    explicit Small(int w) : n(w), images(all_images(w)) {
        for (int k=0; k<=n; k++) chain |= flag(bit(n)-bit(k));
        Words p(n);
        iota(p.begin(),p.end(),0);
        do {
            Words q(bit(n));
            for (int x=0; x<bit(n); ++x) for (int i=0; i<n; ++i)
                if (x&bit(i)) q[x] |= bit(p[i]);
            maps.push_back(q);
        } while (next_permutation(p.begin(),p.end()));
    }
    Word accepts(const Gates& v, const Gates& f) const {
        Word out=0;
        for (int x=0; x<bit(n); ++x)
            if (apply_gates(apply_gates(x,v),f)==goal(n,x)) out|=flag(x);
        demand((out&chain)==chain,"lost sorted word");
        return out;
    }
    static bool subset(const Samples& a, const Samples& b) {
        for (size_t i=0; i<a.size(); ++i) if (a[i] & ~b[i]) return false;
        return true;
    }
    const Samples& family(Word y) {
        auto it=cache.find(y);
        if (it!=cache.end()) return it->second;
        set<Word> placements;
        for (const auto& p : maps) {
            Word b=0;
            for (int x=0; x<bit(n); x++) if (y&flag(x)) b|=flag(p[x]);
            if (!(chain&~b)) placements.insert(b);
        }
        Samples result((images.size()+63)/64);
        for (Word b : placements) for (size_t i=0; i<images.size(); ++i)
            if (!(images[i]&~b)) result[i/64] |= flag(i%64);
        return cache.emplace(y,std::move(result)).first->second;
    }
    void compare(const Library& lib) {
        vector<Samples> maximal;
        for (const auto& item : lib.types) {
            const auto& t=item.second;
            auto group=family(accepts(t.v,t.f));
            for (const auto& u : maximal)
                demand(!subset(u,group) && !subset(group,u), "containment in library");
            maximal.push_back(std::move(group));
        }
        Gates row;
        vector<Gates> rows;
        matchings(n,bit(n)-1,row,rows);
        set<Word> outcomes;
        for (const auto& v : rows) for (const auto& f : rows)
            outcomes.insert(accepts(v,f));
        for (Word y : outcomes) {
            const auto& s=family(y);
            bool ok=false;
            for (const auto& t : maximal) if (subset(s,t)) {
                ok=true;
                break;
            }
            demand(ok, "no single library entry covers the whole family");
        }
        int extendible=0;
        for (size_t i=0; i<images.size(); ++i) {
            bool raw=false, list=false;
            for (Word y : outcomes) if (!(images[i]&~y)) {
                raw=true;
                break;
            }
            for (const auto& t : maximal) if (t[i/64]&flag(i%64)) list=true;
            demand(raw==list,"ordinary completion differs from permuted completion");
            extendible+=raw;
        }
        cout<<"small "<<n<<" images "<<images.size()<<" extendible "<<extendible
            <<" endings "<<rows.size()*rows.size()<<" permutations "<<maps.size()
            <<" distinct domains "<<outcomes.size()<<endl;
    }
};

int read_int() {
    int a;
    demand(bool(cin>>a), "incomplete input");
    return a;
}
void check(int n) {
    Library lib(n);
    if (n<=6) Small(n).compare(lib);
    int total=0;
    set<string> supplied;
    for (size_t k=0; k<lib.types.size(); ++k) {
        string key;
        demand(bool(cin>>key),"missing record");
        if (key=="-") key.clear();
        demand(lib.types.count(key) && supplied.insert(key).second, "unknown or repeated type");
        int length=read_int();
        demand(length>=0, "malformed example");
        Gates q;
        for (int j=0; j<length; ++j) {
            int a=read_int(), b=read_int();
            demand(0<=a && a<b && b<n, "invalid example comparison");
            q.emplace_back(a,b);
        }
        Words x=cube(n,q);
        demand(read_int()==int(x.size()), "wrong image size");
        array<int,width+1> count{};
        for (int v : x) {
            demand(read_int()==v, "image mismatch");
            count[n-ones(v)]++;
        }
        total+=int(x.size());
        for (const auto& item : lib.types)
            demand(item.second.covers(x,count)==(item.first==key), "witness collision");
    }
    cout<<"library "<<n<<" coarse "<<lib.coarse<<" saturated "<<lib.free_pair
        <<" types "<<lib.types.size()<<" fixed "<<lib.reflected
        <<" words "<<total<<endl;
}
}

int main(int argc, char** argv) {
    try {
        demand(argc==2,"supply one width");
        int n=std::stoi(argv[1]);
        demand(n>=1 && n<=width,"verification width out of range");
        check(n);
        std::string extra;
        demand(!(std::cin>>extra) && std::cin.eof(), "extra input");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
