// A separate audit of the ordinary comparison layers in the sparse case.
// Use 512 scalar input words, compress at each cut, and compute a single
// truth vector per formula, before computing the accepted subsets.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::string;
using std::vector;
using Mask = std::uint64_t;
using Site = int;
using Wires = std::array<int,9>;
using Rows = vector<Wires>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid sparse case");
}

string encode(const Wires& p) {
    string s;
    for (int i=0; i<9; ++i) {
        require(0<=p[i] && p[i]<9 && p[p[i]]==i);
        s+=char('0'+p[i]);
    }
    return s;
}

Wires decode(const string& s) {
    require(s.size()==9);
    Wires p{};
    for (int i=0; i<9; ++i) p[i]=s[i]-'0';
    require(encode(p)==s);
    return p;
}

Rows generate() {
    // An involution on [0,j] either fixes j or pairs j to a fixed
    // point of its restriction after deleting j.
    Rows r{decode("012345678")};
    for (int j=1; j<9; ++j) {
        int k=int(r.size());
        for (int t=0; t<k; ++t) for (int i=0; i<j; ++i) {
            Wires p=r[t];
            if (p[i]!=i) continue;
            p[i]=j;
            p[j]=i;
            r.push_back(p);
        }
    }
    std::sort(r.begin(),r.end());
    require(r.size()==2620 && std::adjacent_find(r.begin(),r.end())==r.end());
    return r;
}

int move_word(int x,const Wires& p) {
    int y=0;
    for (Site i=0; i<9; ++i) {
        int j=p[i],a=x>>i&1,b=x>>j&1;
        y|=(i<j ? std::min(a,b):std::max(a,b))<<i;
    }
    return y;
}

struct Image {
    vector<int> words;
    Mask low=0,high=0;
    vector<Mask> columns=vector<Mask>(9,0);
    void add(int y) {
        auto bit=Mask(1)<<words.size();
        words.push_back(y);
        for (Site j=0; j<9; ++j) if (y>>j&1) columns[j]|=bit;
        if (__builtin_popcount(unsigned(y))==4) low|=bit;
        else high|=bit;
    }
    Image(const string& first) {
        std::set<int> outputs;
        Wires left=decode(first.substr(0,9)),right=decode(first.substr(9));
        for (int x=0; x<512; ++x)
            if (__builtin_popcount(unsigned(x))==4 || __builtin_popcount(unsigned(x))==5)
                outputs.insert(move_word(move_word(x,left),right));
        require(outputs.size()<=63);
        for (int y:outputs) add(y);
    }
    Image(const Image& before,const Wires& row) {
        std::array<bool,512> seen{};
        for (int x:before.words) {
            int y=move_word(x,row);
            if (!seen[y]) { add(y); seen[y]=true; }
        }
    }
    bool active(const Wires& row) const {
        for (int i=0; i<9; ++i) if (i<row[i]) {
            Mask a=columns[i], b=columns[row[i]];
            if (!(a&~b) || !(b&~a)) return false;
        }
        return true;
    }
};

void expand(vector<Mask>& columns) {
    vector<Mask> next;
    for (Mask a:columns) for (Mask b:columns)
        next.push_back(a<=b?a|b:a&b);
    std::sort(next.begin(),next.end());
    next.erase(std::unique(next.begin(),next.end()),next.end());
    columns.swap(next);
}

bool union_test(const vector<Mask>& columns, Mask low, Mask high, Mask invert) {
    // OR at the root. Enumerate children that reject all negatives.
    // A child is either a single column or an AND/OR of two columns.
    // For a fixed pair keep the larger accepted set if both gates work.
    vector<Mask> live;
    auto sufficient=[&](Mask x) {
        for (Mask old:live) if (!(x&~old)) return;
        auto contained=[&](Mask old) { return !(old&~x); };
        live.erase(std::remove_if(live.begin(),live.end(),contained),live.end());
        live.push_back(x);
    };
    for (size_t i=0; i<columns.size(); ++i) {
        Mask a=columns[i]^invert;
        for (size_t j=0; j<=i; ++j) {
            Mask b=columns[j]^invert;
            if ((a&b)&low) continue;
            if ((a|b)&low) sufficient((a&b)&high);
            else sufficient((a|b)&high);
        }
    }
    std::sort(live.begin(),live.end(),[](Mask a,Mask b) {
        return __builtin_popcountll(a)>__builtin_popcountll(b);
    });
    int n=__builtin_popcountll(high);
    for (size_t i=0; i<live.size(); ++i) {
        int k=__builtin_popcountll(live[i]);
        if (k*2<n) break;
        for (size_t j=i; j<live.size(); ++j) {
            if (k+__builtin_popcountll(live[j])<n) break;
            if ((live[i]|live[j])==high) return true;
        }
    }
    return false;
}

int passes(const Image& after,int depth) {
    auto v=after.columns;
    if (depth>=3) expand(v);
    if (depth>=4) expand(v);
    auto p=after.high,q=after.low;
    int a=union_test(v,p,q,p|q);
    int b=union_test(v,q,p,0);
    return a+2*b;
}

struct Run {
    Rows rows=generate();
    std::set<string> results;
    std::array<int,5> used{},kept{},total{};
    void visit(const Image& img,const string& path,int depth) {
        for (auto& row:rows) {
            ++total[depth];
            if (!img.active(row)) continue;
            ++used[depth];
            Image next(img,row);
            int gate=passes(next,depth);
            if (!gate) continue;
            ++kept[depth];
            require(depth>2);
            string name=path+encode(row);
            results.insert("survivor "+std::to_string(depth)+" "+name+" "+std::to_string(gate));
            visit(next,name,depth-1);
        }
    }
    void go(const string& start) {
        Image img(start);
        visit(img,start,4);
        for (const auto& s:results) std::cout<<s<<"\n";
        std::cout<<"case "<<start<<" "<<__builtin_popcountll(img.low)
                 <<" "<<__builtin_popcountll(img.high);
        for (int t=4; t>=2; --t)
            std::cout<<" "<<total[t]<<" "<<used[t]<<" "<<kept[t];
        std::cout<<std::endl;
    }
};
}

int main(int argc,char** argv) {
    require(argc==2);
    Run().go(argv[1]);
}
