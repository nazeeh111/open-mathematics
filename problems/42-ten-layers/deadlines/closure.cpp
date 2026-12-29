// Independent check of five free levels after a one-gate first layer
// and a full second row. Enumerate all depth-four columns correct on
// the positive tests, then close their negative error sets upwards.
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
using Word = std::uint32_t;
using Mask = std::uint64_t;
using std::vector;
using std::string;

void require(bool ok) {
    if (!ok) throw std::runtime_error("inconsistent closure");
}

struct Family {
    vector<Mask> bits;
    explicit Family(int count) {
        require(count>=6 && count<=30);
        bits.resize(1u<<(count-6));
    }
    void add(Word a) { bits[a>>6] |= Mask(1)<<(a&63); }
    long long cardinality() const {
        long long t=0;
        for (Mask x:bits) t+=__builtin_popcountll(x);
        return t;
    }
    void upwards() {
        // Increasing one of the six low bits stays within this word.
        for (auto& x:bits) {
            x|=(x&0x5555555555555555ull)<<1;
            x|=(x&0x3333333333333333ull)<<2;
            x|=(x&0x0f0f0f0f0f0f0f0full)<<4;
            x|=(x&0x00ff00ff00ff00ffull)<<8;
            x|=(x&0x0000ffff0000ffffull)<<16;
            x|=(x&0x00000000ffffffffull)<<32;
        }
        for (size_t gap=1; gap<bits.size(); gap*=2)
            for (size_t i=0; i<bits.size(); i+=2*gap)
                for (size_t j=i; j<i+gap; ++j) bits[j+gap]|=bits[j];
    }
    bool separated() const {
        // Complement all coordinates, both between and within words.
        for (size_t k=0; k<bits.size()/2; ++k) {
            Mask x=bits[k], y=bits[bits.size()-1-k];
            while (x) {
                int offset=__builtin_ctzll(x);
                if ((y>>(63-offset))&1) return false;
                x&=x-1;
            }
        }
        return true;
    }
};

struct Case {
    int width=0;
    vector<Mask> columns=vector<Mask>(9,0);
    Mask high=0, low=0;
    explicit Case(const string& code,bool dual) {
        // Read bits from the left, then carry one array through both rows.
        require(code.size()==18);
        std::set<int> words;
        for (int t=0; t<512; ++t) {
            int size=__builtin_popcount(unsigned(t));
            if (size!=4 && size!=5) continue;
            std::array<int,9> in{};
            for (int j=0; j<9; ++j) in[j]=t>>(8-j)&1;
            for (int r:{0,9}) for (int i=0; i<9; ++i) {
                int j=code[r+i]-'0';
                require(0<=j && j<9 && code[r+j]=='0'+i);
                if (i<j && in[i]>in[j]) std::swap(in[i],in[j]);
            }
            int y=0;
            for (int a:in) y=2*y+(a^dual);
            words.insert(y);
        }
        require(words.size()<=60);
        for (int size:{4,5}) for (int x:words) if (__builtin_popcount(unsigned(x))==size) {
            int index=__builtin_popcountll(low|high);
            Mask b=Mask(1)<<index;
            if (size==4) low|=b;
            else high|=b;
            for (int i=0; i<9; ++i) if (x>>i&1) columns[i]|=b;
        }
        width=__builtin_popcountll(low);
        require(width>6 && width<=30 && __builtin_popcountll(high)<=30);
    }

    void more() {
        vector<Mask> all;
        all.reserve(columns.size()*columns.size());
        for (auto x:columns) for (auto y:columns)
            all.push_back(x<y ? x&y:x|y);
        std::sort(all.begin(),all.end());
        all.erase(std::unique(all.begin(),all.end()),all.end());
        columns.swap(all);
    }

    void solve() {
        for (int i=0; i<3; ++i) more();
        // With the same positive part, a smaller negative part dominates.
        // Numeric order encounters all its subsets first.
        vector<Word> keep, whole;
        using Item = std::pair<Word,Word>;
        vector<Item> other;
        Mask last=~Mask(0);
        for (Mask s:columns) {
            Mask hits=s&high;
            if (hits!=last) { keep.clear(); last=hits; }
            Word a=Word(s&low);
            if (std::any_of(keep.begin(),keep.end(),[&](Word b){return !(b&~a);}))
                continue;
            keep.push_back(a);
            if (hits==high) whole.push_back(a);
            else other.emplace_back(Word((high^hits)>>width),a);
        }
        Family f(width);
        for (auto x:whole) for (auto y:whole) f.add(x&y);
        // A union using a member of whole is dominated by that member.
        // Group by the low bits of the missing positive sets. Test every
        // disjoint pair in the remaining bins, using either order.
        constexpr Word span=1<<12, strip=span-1;
        vector<vector<Item>> bins(span);
        for (auto [u,a]:other) {
            Word r=u&strip;
            bins[r].emplace_back(u>>12,a);
        }
        for (Word key=0; key<span; ++key) {
            const auto& first=bins[key];
            if (first.empty()) continue;
            Word rest=strip^key;
            for (Word j=rest;; j=(j-1)&rest) {
                const auto& second=bins[j];
                if (j<=key && !second.empty()) {
                    for (auto [x,a]:first) for (auto [y,b]:second)
                        if (!(x&y)) f.add(a|b);
                }
                if (!j) break;
            }
        }
        auto n=f.cardinality();
        f.upwards();
        require(f.separated());
        std::cout<<"closure "<<width<<" "<<columns.size()<<" "
                 <<whole.size()+other.size()<<" "<<whole.size()<<" "
                 <<n<<" "<<f.cardinality()<<std::endl;
    }
};
}

int main(int argc,char** argv) {
    require(argc==3 && (string(argv[2])=="and" || string(argv[2])=="or"));
    Case(argv[1], string(argv[2])=="or").solve();
}
