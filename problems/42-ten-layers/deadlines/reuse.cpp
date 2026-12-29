// Two comparison layers followed by five arbitrary levels of two-input
// AND/OR. Search both orientations. A hit includes a formula in prefix form.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using std::vector;
using Word = std::uint32_t;
using std::string;

void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or enumeration");
}

int pop(Word x) { return __builtin_popcount(x); }

struct Sig {
    Word a,b;
    Sig meet(Sig y) const { return {a&y.a,b|y.b}; }
    Sig join(Sig y) const { return {a|y.a,b&y.b}; }
    bool operator<(Sig y) const { return std::tie(a,b)<std::tie(y.a,y.b); }
    bool operator==(Sig y) const { return a==y.a && b==y.b; }
};

vector<Sig> tables[4];
int neg, pos;
bool dual;

void start(const string& code) {
    check(code.size()==18);
    std::set<int> image[2];
    for (int input=0; input<512; ++input) {
        int side=pop(input)-4;
        if (side!=0 && side!=1) continue;
        int x=input;
        for (int t:{0,9}) {
            int y=0;
            for (int j=0; j<9; ++j) {
                int i=code[t+j]-'0';
                check(0<=i && i<9 && code[t+i]-'0'==j);
                int a=x>>i&1, b=x>>j&1;
                y|=(i<j ? (a|b):(a&b))<<j;
            }
            x=y;
        }
        image[side].insert(x);
    }
    neg=int(image[0].size());
    pos=int(image[1].size());
    check(neg<=32 && pos<=32);
    for (int i=0; i<9; ++i) {
        Sig x{0,0};
        for (int w:image[0]) x.a=(x.a<<1)|(w>>i&1);
        for (int w:image[1]) x.b=(x.b<<1)|((w>>i&1)^1);
        tables[0].push_back(x);
    }
    for (int t=1; t<=3; ++t) {
        auto& v=tables[t];
        const auto& p=tables[t-1];
        v.reserve(p.size()*p.size());
        for (size_t i=0; i<p.size(); ++i) {
            v.push_back(p[i]);
            for (size_t j=0; j<i; ++j) {
                v.push_back(p[i].join(p[j]));
                v.push_back(p[i].meet(p[j]));
            }
        }
        std::sort(v.begin(),v.end());
        v.erase(std::unique(v.begin(),v.end()),v.end());
    }
    std::cout<<"opening "<<code<<" "<<neg<<" "<<pos;
    for (auto& v:tables) std::cout<<" "<<v.size();
    std::cout<<std::endl;
}

string label(bool is_and) { return is_and!=dual ? "&" : "|"; }

string formula(Sig x,int t=3) {
    if (!t) {
        for (int i=0; i<9; ++i)
            if (tables[0][i]==x) return std::to_string(i+1);
    } else {
        const auto& v=tables[t-1];
        for (Sig y:v) if (y==x) return formula(y,t-1);
        for (size_t i=0; i<v.size(); ++i) for (size_t j=0; j<i; ++j) {
            auto f=v[i],g=v[j];
            for (bool meet:{false,true})
                if ((meet?f.meet(g):f.join(g))==x)
                    return label(meet)+formula(f,t-1)+formula(g,t-1);
        }
    }
    throw std::runtime_error("missing expression");
}

struct Node {
    Sig f,g;
    bool meet;
    string print() const {
        if (f==g) return formula(f);
        return label(meet)+formula(f)+formula(g);
    }
};

// The two nonnegative indices used below are only masks of test words.
// Bucketing by ten coordinates is an acceleration of disjointness tests.
constexpr Word bins=1<<10, strip=bins-1;
constexpr int bound=32;
struct Operand { Word residual; Sig value; };
struct Seek {
    vector<Sig> accepts;
    std::array<vector<Sig>,bins> by_a, by_b;
    std::map<Word,Node> short_side;
    std::array<vector<Operand>,bound+1> sizes;
    void collect() {
        for (Sig x:tables[3]) {
            by_a[x.a&strip].push_back(x);
            if (!x.b) accepts.push_back(x);
            if (pop(x.a)<=neg/2) by_b[x.b&strip].push_back(x);
        }
        for (auto& v:by_b)
            std::sort(v.begin(),v.end(),[](Sig x,Sig y) {
                return pop(x.b)<pop(y.b);
            });
        for (size_t i=0; i<accepts.size(); ++i)
            for (size_t j=0; j<=i; ++j) {
                auto f=accepts[i],g=accepts[j];
                Word a=f.a&g.a;
                if (pop(a)<=neg/2) short_side.emplace(a,Node{f,g,true});
            }
        // Look at the argument with MORE misses first. The mate misses
        // at most the smaller of this number and the remaining capacity.
        for (Sig f:tables[3]) if (pop(f.a)<=neg/2) {
            int k=pop(f.b), limit=std::min(k,pos-k);
            Word free=strip&~f.b;
            for (Word r=free;; r=(r-1)&free) {
                for (Sig g:by_b[r]) {
                    if (pop(g.b)>limit) break;
                    Word a=f.a|g.a;
                    if (!(f.b&g.b) && pop(a)<=neg/2)
                        short_side.emplace(a,Node{f,g,false});
                }
                if (!r) break;
            }
        }
    }

    bool disjoint(int width, bool meet, Node& answer) const {
        for (int i=0; 2*i<=width; ++i) if (!sizes[i].empty())
            for (int j=i; i+j<=width; ++j) if (!sizes[j].empty())
                for (const auto& x:sizes[i]) for (const auto& y:sizes[j])
                    if (!(x.residual&y.residual)) {
                        answer={x.value,y.value,meet};
                        return true;
                    }
        return false;
    }

    bool mate(Word mask, Node& answer) {
        // An AND must have two operands correct on all positives, with
        // errors disjoint on mask. An OR must have both operands correct
        // on mask, with disjoint sets of missed positives.
        for (auto& v:sizes) v.clear();
        for (Sig f:accepts) {
            Word u=f.a&mask;
            sizes[pop(u)].push_back({u,f});
        }
        if (disjoint(pop(mask),true,answer)) return true;
        for (auto& v:sizes) v.clear();
        Word free=strip&~mask;
        for (Word r=free;; r=(r-1)&free) {
            for (Sig f:by_a[r]) if (!(f.a&mask))
                sizes[pop(f.b)].push_back({f.b,f});
            if (!r) break;
        }
        return disjoint(pos,false,answer);
    }

    void prove() {
        collect();
        std::array<int,bound+1> histogram{};
        for (const auto& term:short_side) ++histogram[pop(term.first)];
        std::cout<<"root "<<label(true)<<" "<<accepts.size()<<" "
                 <<short_side.size();
        for (int k=0; k<=bound; ++k)
            if (histogram[k]) std::cout<<" "<<k<<"/"<<histogram[k];
        std::cout<<std::endl;
        for (const auto& [mask,left]:short_side) {
            Node right{};
            if (mate(mask,right)) {
                std::cout<<"hit "<<label(true)+left.print()+right.print()<<std::endl;
                return;
            }
        }
        std::cout<<"excluded "<<label(true)<<std::endl;
    }
};
}

int main(int argc,char** argv) {
    check(argc==3);
    start(argv[1]);
    std::string orientation=argv[2];
    check(orientation=="and" || orientation=="or");
    dual=orientation=="or";
    if (dual) {
        std::swap(neg,pos);
        for (auto& v:tables) for (Sig& f:v) std::swap(f.a,f.b);
    }
    Seek().prove();
}
