// A finite proof of the nine-input lower bound.  C++17, no solver.
// A signature consists of two sets of errors on the middle levels.
// The order of the bits and the action of the four pairs are checked below.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using std::vector;
using Mask = std::uint64_t;
constexpr int width = 9;
constexpr int level = 35;
using Order = std::array<int, level>;

void check(bool condition) {
    if (!condition) throw std::runtime_error("inconsistent enumeration");
}

int size_of(Mask s) { return __builtin_popcountll(s); }
Mask bit(int i) { return Mask(1)<<i; }

struct Test {
    Mask a; // false positives at weight four
    Mask b; // false negatives at weight five

    bool operator<(const Test& y) const {
        return std::tie(b,a)<std::tie(y.b,y.a);
    }
    bool operator==(const Test& y) const { return a==y.a && b==y.b; }
};

vector<int> words(int ones) {
    vector<int> out;
    for (int x=(1<<width)-1; x>=0; --x) {
        if (size_of(x)!=ones) continue;
        bool ordered=true;
        for (int i=0; i<8; i+=2) if ((x>>i & 3)==1) ordered=false;
        if (ordered) out.push_back(x);
    }
    check(out.size()==level);
    return out;
}

vector<Test> leaves(const vector<int>& low, const vector<int>& high) {
    vector<Test> out;
    for (int i=0; i<width; ++i) {
        Test x{0,0};
        for (int j=0; j<level; ++j) {
            if (low[j] & bit(i)) x.a |= bit(j);
            if (!(high[j] & bit(i))) x.b |= bit(j);
        }
        out.push_back(x);
    }
    return out;
}

// Duplicating a gate input retains every shorter formula.
vector<Test> next_layer(const vector<Test>& old) {
    vector<Test> out;
    out.reserve(old.size()*old.size());
    for (size_t i=0; i<old.size(); ++i) {
        Test f=old[i];
        out.push_back(f);
        for (size_t j=0; j<i; ++j) {
            Test g=old[j];
            out.push_back({f.a&g.a, f.b|g.b});
            out.push_back({f.a|g.a, f.b&g.b});
        }
    }
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

struct Action {
    Order on_low, on_high;

    static Order induce(const vector<int>& level_words, const int* p) {
        Order dest{};
        for (int j=0; j<level; ++j) {
            int x=level_words[j], y=x&256;
            for (int i=0; i<4; ++i) y|=((x>>(2*i))&3)<<(2*p[i]);
            auto it=std::find(level_words.begin(),level_words.end(),y);
            check(it!=level_words.end());
            dest[j]=int(it-level_words.begin());
        }
        check(std::set<int>(dest.begin(),dest.end()).size()==level);
        return dest;
    }
    static Mask move(Mask a, const Order& dest) {
        Mask y=0;
        while (a) {
            y |= bit(dest[__builtin_ctzll(a)]);
            a &= a-1;
        }
        return y;
    }
    Test apply(Test x) const { return {move(x.a,on_low),move(x.b,on_high)}; }
};

vector<Action> actions(const vector<int>& low, const vector<int>& high) {
    vector<Action> group;
    int p[4]={0,1,2,3};
    do {
        group.push_back({Action::induce(low,p),Action::induce(high,p)});
    } while (std::next_permutation(p,p+4));
    check(group.size()==24);
    return group;
}

bool least(Test x, const vector<Action>& group) {
    for (const auto& g:group) if (g.apply(x)<x) return false;
    return true;
}

int conjunction(const vector<Test>& table) {
    // For AND to be one throughout the positive level, both operands must be.
    vector<Mask> good;
    for (Test x:table) if (!x.b) good.push_back(x.a);
    int best=level;
    for (auto a:good) for (auto c:good) best=std::min(best,size_of(a&c));
    std::cout<<"AND operands "<<good.size()<<" minimum "<<best<<std::endl;
    check(good.size()==7693);
    return best;
}

struct Candidate {
    std::set<Mask> orbit;
    int pairs=0;
};

std::map<Mask,Candidate> short_lists(const vector<Test>& table,
                                     const vector<Action>& group) {
    // The union of the two false-positive sets must have size at most 17.
    // Disjoint false-negative sets imply one of them has size at most 17.
    vector<Test> first, second;
    int before=0;
    for (Test x:table) if (size_of(x.a)<=17) {
        second.push_back(x);
        if (size_of(x.b)<=17) {
            ++before;
            if (least(x,group)) first.push_back(x);
        }
    }
    std::cout<<"OR operands "<<second.size()<<" "<<before<<" "<<first.size()<<std::endl;
    check(second.size()==422594 && before==218137 && first.size()==9974);

    std::map<Mask,Candidate> result;
    int pairs=0;
    for (Test f:first) for (Test g:second) {
        if (f.b&g.b) continue;
        Mask u=f.a|g.a;
        if (size_of(u)>17) continue;
        std::set<Mask> orbit;
        for (const auto& p:group) orbit.insert(Action::move(u,p.on_low));
        Candidate& c=result[*orbit.begin()];
        if (c.pairs) check(c.orbit==orbit);
        c.orbit=orbit;
        ++c.pairs;
        ++pairs;
    }
    std::cout<<"pairs "<<pairs<<" orbits "<<result.size()<<std::endl;
    check(pairs==54 && result.size()==26);
    return result;
}

std::pair<int,int> remaining(const vector<Test>& table, Mask errors) {
    // A second OR must reject everything in the first list. Keep every
    // eligible operand. The size inequality is used only as a lower bound.
    std::array<vector<Mask>,level+1> bin;
    int count=0;
    for (const auto& f:table) if (!(f.a&errors)) {
        bin[size_of(f.b)].push_back(f.b);
        ++count;
    }
    int best=level;
    for (int j=0; j<=level; ++j) if (!bin[j].empty()) {
        for (int k=j; k<=level && j+k-level<best; ++k) if (!bin[k].empty()) {
            for (auto a:bin[j]) for (auto b:bin[k])
                best=std::min(best,size_of(a&b));
        }
    }
    return {count,best};
}

void prove() {
    auto low=words(4), high=words(5);
    auto group=actions(low,high);
    auto table=leaves(low,high);
    for (int k:{73,1977,627051}) {
        table=next_layer(table);
        std::cout<<"functions "<<table.size()<<std::endl;
        check(int(table.size())==k);
    }

    // By complementing every bit and interchanging the two ports of each
    // pair the root can be taken to be AND. Both children must be positive
    // everywhere on the high level, with disjoint low-level errors.
    int bound=conjunction(table);
    check(bound==21);
    auto choices=short_lists(table,group);
    std::map<Mask,int> all;
    for (const auto& [mask,c]:choices) {
        // Even the larger error list cannot come from an AND.
        check(size_of(mask)+bound>level);
        auto [count,best]=remaining(table,mask);
        check(count>0 && best>0);
        std::cout<<"case "<<mask<<" "<<size_of(mask)<<" "<<c.pairs<<" "
                 <<c.orbit.size()<<" "<<count<<" "<<best<<std::endl;
        for (auto x:c.orbit) check(all.emplace(x,best).second);
    }
    check(all.size()==362);
    for (auto [mask,c]:all) std::cout<<"hole "<<mask<<" "<<c<<"\n";
    std::cout<<"No depth-five expression after the first matching."<<std::endl;
}
}

int main() { prove(); }
