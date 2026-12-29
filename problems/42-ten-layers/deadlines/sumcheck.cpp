// Check median depth after a first matching by complete truth tables.
// Choose OR at the root. No variable permutation is used in the search.
// Children at depth four must give zero on every word of the low level.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using std::vector;
using Table = std::pair<Mask, Mask>; // one positions on low and high level
void require(bool x) {
    if (!x) throw std::runtime_error("failed independent check");
}
Mask bit(int i) { return Mask(1) << i; }
int weight(Mask x) { return __builtin_popcountll(x); }

// Build every sum in the product of chains of lengths 2,2,...,2,1.
// Position one of a pair is the low output. A count of one sets its high output.
void chains(int pairs, int total, int word, vector<int>& words) {
    if (total < 0 || total > 2*pairs+1) return;
    if (!pairs) {
        words.push_back((word<<1)|total);
        return;
    }
    for (int k=0; k<=2; ++k) {
        int pattern = (1<<k)-1;
        chains(pairs-1, total-k, (word<<2)|pattern, words);
    }
}

vector<Table> begin_columns(int n, int& size) {
    vector<int> low, high;
    chains(n/2,n/2,0,low);
    chains(n/2,n/2+1,0,high);
    require(low.size()==high.size() && high.size()<64);
    size=int(low.size());
    vector<Table> leaves(n);
    for (int k=0; k<size; ++k) {
        require(weight(low[k])==n/2 && weight(high[k])==n/2+1);
        for (int i=0; i<n; ++i) {
            if (low[k] & bit(n-1-i)) leaves[i].first |= bit(k);
            if (high[k] & bit(n-1-i)) leaves[i].second |= bit(k);
        }
    }
    return leaves;
}

vector<Table> close_once(const vector<Table>& columns) {
    vector<Table> r;
    r.reserve(columns.size()*columns.size());
    for (size_t j=0; j<columns.size(); ++j) {
        auto [a,b] = columns[j];
        r.emplace_back(a,b);
        for (size_t i=0; i<j; ++i) {
            auto [c,d] = columns[i];
            r.emplace_back(a&c,b&d);
            r.emplace_back(a|c,b|d);
        }
    }
    std::sort(r.begin(),r.end());
    r.erase(std::unique(r.begin(),r.end()),r.end());
    return r;
}

// If the child is an OR, its two inputs must be zero on the entire low level.
int best_union(const vector<Table>& col) {
    int best=0;
    for (auto [a,b]:col) {
        if (a) break;
        for (auto [c,d]:col) {
            if (c) break;
            best=std::max(best,weight(b|d));
        }
    }
    return best;
}

// Find every zero-safe AND that covers at least half the high level.
// Partition the second-input list by its values on the first r low tests.
// Disjointness there lets us skip entire lists.
std::set<Mask> intersections(const vector<Table>& col, int m) {
    std::set<Mask> found;
    int need=(m+1)/2;
    int r=std::min(12,m);
    unsigned mask=(1u<<r)-1;
    vector<vector<Table>> buckets(1u<<r);
    for (auto [a,b]:col) if (weight(b)>=need) {
        buckets[a&mask].emplace_back(a,b);
    }
    for (auto [a,b]:col) {
        if (weight(b)<need) continue;
        unsigned free=unsigned(~a)&mask;
        for (unsigned key=free;; key=(key-1)&free) {
            for (auto [c,d]:buckets[key]) {
                if (a&c) continue;
                if (weight(b&d)>=need) found.insert(b&d);
            }
            if (!key) break;
        }
    }
    return found;
}

// It suffices to retain inclusion-minimal sets of forbidden ones.
// A smaller set can only help when taking an intersection.
vector<Mask> residual(const vector<Table>& all, Mask missing) {
    vector<Mask> v;
    for (auto [low,high]:all) if ((high&missing)==missing) v.push_back(low);
    std::sort(v.begin(),v.end());
    v.erase(std::unique(v.begin(),v.end()),v.end());
    vector<Mask> small;
    for (auto x:v) {
        bool redundant=false;
        for (auto y:small) if (!(y&~x)) {
            redundant=true;
            break;
        }
        if (!redundant) small.push_back(x);
    }
    return small;
}
int best_residual(const vector<Mask>& v, int size) {
    int best=size;
    for (auto a:v) for (auto b:v) best=std::min(best,weight(a&b));
    return best;
}

// Convert our high-level holes into the other checker's low-level order by
// exchanging the two sites of every pair and complementing all bits.
Mask translate(Mask holes) {
    vector<int> high;
    chains(4,5,0,high);
    vector<int> labels;
    for (int x:high) {
        int y=0;
        for (int j=0; j<9; j++) {
            int site = j==8 ? j : (j^1);
            if (!(x&bit(8-site))) y |= int(bit(j));
        }
        require(weight(y)==4 && !(y&~(y>>1)&85));
        labels.push_back(y);
    }
    auto order=labels;
    std::sort(order.begin(),order.end());
    require(order.size()==35 && std::unique(order.begin(),order.end())==order.end());
    Mask result=0;
    for (int j=0; j<35; ++j) if (holes&bit(j)) {
        int k=int(std::find(order.begin(),order.end(),labels[j])-order.begin());
        result |= bit(34-k);
    }
    return result;
}

void check(int n) {
    int m=0;
    auto x=begin_columns(n,m);
    std::cout<<"width "<<n<<" level "<<m<<" leaves "<<x.size();
    for (int d=1; d<=3; ++d) {
        x=close_once(x);
        std::cout<<" "<<x.size();
    }
    std::cout<<std::endl;
    Mask full=bit(m)-1;
    int u=best_union(x);
    std::cout<<"maximum OR coverage "<<u<<std::endl;
    auto hits=intersections(x,m);
    std::cout<<"AND covering half "<<hits.size()<<std::endl;

    if (n<9) {
        // At small widths allow both kinds of root child.
        for (auto [a,b]:x) {
            if (a) break;
            for (auto [c,d]:x) {
                if (c) break;
                if (2*weight(b|d)>=m) hits.insert(b|d);
            }
        }
        bool found=false;
        for (Mask y:hits) {
            Mask missing=full^y;
            if (!best_residual(residual(x,missing),m)) found=true;
            if (found) break;
            for (auto [a,b]:x) {
                if (a) break;
                for (auto [c,d]:x) {
                    if (c) break;
                    if ((y|b|d)==full) found=true;
                }
                if (found) break;
            }
            if (found) break;
        }
        require(found);
        std::cout<<"positive control passed"<<std::endl;
        return;
    }

    require(n==9 && m==35 && u==14 && hits.size()==362);
    std::map<Mask,int> required;
    for (Mask y:hits) {
        auto missing=full^y;
        require(weight(missing)>u);
        auto v=residual(x,missing);
        int best=best_residual(v,m);
        require(best>0);
        bool inserted=required.emplace(translate(missing),best).second;
        require(inserted);
    }
    for (auto [key,count]:required) std::cout<<"hole "<<key<<" "<<count<<"\n";
    std::cout<<"checked every residual"<<std::endl;
}
}

int main() {
    for (int n:{3,5,7,9}) check(n);
}
