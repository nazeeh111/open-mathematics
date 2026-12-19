// Enumerate ternary images of three row matchings on 3 to 9 columns.
// A trit is encoded by two ordered bits. The low half stores the minima.
// A pruning by inclusion requires an explicit map on all ternary words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int width = 9;
using U = std::uint64_t;
using Row = std::vector<std::pair<int, int>>;
using List = std::vector<int>;
using Index = std::array<int, width>;

int n, mask;
int first(int v) { return __builtin_ctz(v); }  // v is nonzero at each call
int size(int v) { return __builtin_popcount(v); }
void require(bool ok) {
    if (!ok) throw std::runtime_error("prefix cover check failed");
}

// There are at most 126 words of any one nonconstant weight.
// Store one count per byte, ignoring the two constant words.
bool fits(U a, U b) {
    constexpr U high = UINT64_C(0x8080808080808080);
    return (((high | b) - a) & high) == high;
}

struct Bits {
    std::array<U, 8> data{};

    void add(int x) { data[x / 64] |= U(1) << (x % 64); }
    bool has(int x) const { return data[x / 64] >> (x % 64) & 1; }
    int count() const {
        int result = 0;
        for (auto v : data) result += __builtin_popcountll(v);
        return result;
    }
    List words() const {
        List result;
        for (unsigned i = 0; i < data.size(); ++i)
            for (U v = data[i]; v; v &= v-1)
                result.push_back(64*i + __builtin_ctzll(v));
        return result;
    }
};

struct Image {
    Bits bits;
    List words;
    List tri, gates;
    std::array<int, 100> shapes{};
    void check_tri(){
        require(!tri.empty() && std::is_sorted(tri.begin(),tri.end()));
        Bits slice;
        for(int x:tri){
            int lo=x&mask, hi=x>>n;
            require(hi<=mask && (lo&hi)==lo);
            if(lo==hi)slice.add(lo);
            ++shapes[10*size(lo)+size(hi)];
        }
        require(slice.data==bits.data);
    }
    U total = 0;
    std::array<U, width> ones{};
    Index above{};  // j in above[i] means x_i <= x_j on all words

    explicit Image(const Bits& s) : bits(s), words(s.words()) {
        above.fill(mask);
        for (int x : words) if (x != 0 && x != mask) {
            U unit = U(1) << (8*(size(x)-1));
            total += unit;
            for (int u = x; u; u &= u-1) {
                int i = first(u);
                ones[i] += unit;
                above[i] &= x;
            }
        }
        for (int i = 0; i <= n; ++i) require(bits.has((1 << n)-(1 << i)));
    }
};

Bits reflect(const Image& a) {
    Bits b;
    for (int x : a.words) {
        int y = 0;
        for (int j = 0; j < n; ++j) if (!(x >> j & 1)) y |= 1 << (n-1-j);
        b.add(y);
    }
    return b;
}

struct Inclusion {
    const Image &a, &b;
    Index dest{};

    bool search(int left, const Index& allowed) {
        if (!left) {
            int seen = 0;
            for (int i = 0; i < n; ++i) seen |= 1 << dest[i];
            require(seen == mask);
            for (int x : a.words) {
                int y = 0;
                for (int u = x; u; u &= u-1) y |= 1 << dest[first(u)];
                if (!b.bits.has(y)) return false;
            }
            std::array<int, 512> code{};
            for(int k=1;k<=mask;k++)code[k]=code[k&(k-1)] | 1<<dest[first(k)];
            for(int x:a.tri){
                int y=code[x&mask] | code[x>>n]<<n;
                if(!std::binary_search(b.tri.begin(),b.tri.end(),y))return false;
            }
            return true;
        }
        int i = first(left);
        for (int p = left; p; p &= p-1)
            if (size(allowed[first(p)]) < size(allowed[i])) i = first(p);
        left ^= 1 << i;
        for (int p = allowed[i]; p; p &= p-1) {
            int j = first(p);
            dest[i] = j;
            Index next = allowed;
            bool feasible = true;
            for (int r = left; r; r &= r-1) {
                int h = first(r);
                int options = allowed[h] & ~(1 << j);
                // Inequalities on the target must hold on the source.
                if (!(a.above[i] >> h & 1)) options &= ~b.above[j];
                if (!(a.above[h] >> i & 1))
                    for (int u = options; u; u &= u-1) {
                        int t = first(u);
                        if (b.above[t] >> j & 1) options ^= 1 << t;
                    }
                if (!options) { feasible = false; break; }
                next[h] = options;
            }
            if (feasible && search(left, next)) return true;
        }
        return false;
    }

    bool found() {
        if (a.tri.size()>b.tri.size() || !fits(a.total, b.total)) return false;
        for(int u=0;u<=n;u++)for(int v=u;v<=n;v++)
            if(a.shapes[10*u+v]>b.shapes[10*u+v])return false;
        Index allowed{};
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j)
                if (fits(a.ones[i], b.ones[j]) &&
                    fits(a.total-a.ones[i], b.total-b.ones[j]) &&
                    size(b.above[j]) <= size(a.above[i])) allowed[i] |= 1 << j;
            if (!allowed[i]) return false;
        }
        return search(mask, allowed);
    }
};

void generate(int free, Row& r, std::vector<Row>& rows) {
    if (!free) { rows.push_back(r); return; }
    int i = first(free);
    free ^= 1 << i;
    generate(free, r, rows);
    for (int a = free; a; a &= a-1) {
        int j = first(a);
        r.emplace_back(i, j);
        generate(free ^ (1 << j), r, rows);
        r.pop_back();
    }
}

int evaluate(int x, const Row& row) {
    for (auto [i, j] : row)
        if ((x >> i & 1) && !(x >> j & 1)) x ^= (1 << i) | (1 << j);
    return x;
}

struct Candidate {
    Bits bits;
    int count;
    List tri, gates;
    bool operator<(const Candidate& b) const {
        if (count != b.count) return count < b.count;
        return tri == b.tri ? gates < b.gates : tri < b.tri;
    }
};

void build() {
    const int layers=3, pairs=n/2;
    require(3 <= n && n <= width && 1 <= layers && 0 <= pairs && 2*pairs <= n);
    mask = (1 << n)-1;
    Row empty, initial;
    std::vector<Row> rows;
    generate(mask, empty, rows);
    std::vector<std::array<std::uint16_t, 1 << width>> table(rows.size());
    for (unsigned j = 0; j < rows.size(); ++j)
        for (int x = 0; x <= mask; ++x) table[j][x] = evaluate(x, rows[j]);
    for (int i = 0; i < 2*pairs; i += 2) initial.emplace_back(i, i+1);
    Bits start;
    for (int x = 0; x <= mask; ++x) start.add(evaluate(x, initial));
    std::vector<Image> family;
    family.emplace_back(start);
    auto& init=family[0];
    for(int lo=0;lo<=mask;lo++)for(int hi=lo;hi<=mask;hi++)if((lo&hi)==lo)
        init.tri.push_back(evaluate(lo,initial)|(evaluate(hi,initial)<<n));
    std::sort(init.tri.begin(),init.tri.end());
    init.tri.erase(std::unique(init.tri.begin(),init.tri.end()),init.tri.end());
    init.check_tri();
    int rowIndex=std::find(rows.begin(),rows.end(),initial)-rows.begin();
    require(rowIndex<int(rows.size()));
    init.gates.push_back(rowIndex);

    for (int layer = 2; layer <= layers; ++layer) {
        std::vector<Candidate> next;
        for (const Image& parent : family) {
            // Verify the shortcut for inactive edges independently.
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                if (!(parent.above[i] >> j & 1)) continue;
                for (int x : parent.words) require((x >> i & 1) <= (x >> j & 1));
            }
            for (unsigned j = 0; j < rows.size(); ++j) {
                bool inert = false;
                for (auto [u, v] : rows[j]) if (parent.above[u] >> v & 1) {
                    inert = true;
                    break;
                }
                if (inert) continue;  // same image with that gate omitted
                Bits z;
                for (int x : parent.words) z.add(table[j][x]);
                List tri;
                for(int x:parent.tri)tri.push_back(table[j][x&mask]|(table[j][x>>n]<<n));
                std::sort(tri.begin(),tri.end());
                tri.erase(std::unique(tri.begin(),tri.end()),tri.end());
                int total=tri.size();
                auto path=parent.gates;
                path.push_back(j);
                next.push_back({z,total,std::move(tri),std::move(path)});
            }
        }
        std::sort(next.begin(), next.end());
        auto stop = std::unique(next.begin(), next.end(), [](const Candidate& a,
                                                            const Candidate& b) {
            return a.tri == b.tri;
        });
        std::vector<Image> keep, dual;
        for (auto p = next.begin(); p != stop; ++p) {
            Image current(p->bits);
            current.tri=p->tri;
            current.gates=p->gates;
            current.check_tri();
            bool covered = false;
            for (unsigned i = 0; i < keep.size(); ++i)
                if (Inclusion{keep[i], current}.found() || Inclusion{dual[i], current}.found()) {
                    covered = true;
                    break;
                }
            if (!covered) {
                keep.push_back(current);
                dual.emplace_back(reflect(current));
                auto& z=dual.back();
                auto flip=[](int x){
                    int y=0;for(int j=0;j<n;j++)y=2*y+1-((x>>j)&1);
                    return y;
                };
                for(int x:current.tri)z.tri.push_back(flip(x>>n)|(flip(x&mask)<<n));
                std::sort(z.tri.begin(),z.tri.end());
                z.check_tri();
            }
        }
        require(!keep.empty());
        std::cout << "layer " << layer << ' ' << next.size() << ' ' << stop-next.begin()
                  << ' ' << keep.size() << std::endl;
        family.swap(keep);
    }
    // Without a fixed first layer or any pruning at the three small widths.
    if(n<=5) {
        int best=1<<(2*n);
        List raw;
        for(int lo=0; lo<=mask; ++lo)
            for(int hi=lo; hi<=mask; ++hi)
                if((lo&hi)==lo) raw.push_back(lo | (hi<<n));
        for(unsigned a=0; a<rows.size(); ++a)
            for(unsigned b=0; b<rows.size(); ++b)
                for(unsigned c=0; c<rows.size(); ++c) {
                    auto eval = [&](int x){return table[c][table[b][table[a][x]]];};
                    std::array<bool,1024> seen{};
                    int count=0;
                    for(int x:raw){
                        int y=eval(x&mask) | (eval(x>>n)<<n);
                        count+=!seen[y];
                        seen[y]=true;
                    }
                    best=std::min(best,count);
                }
        require(best==int(family.front().tri.size()));
    }
    for (const auto& image : family) {
        std::cout << "set";
        for (int j:image.gates) {
            std::cout<<" |";
            for(auto [a,b]:rows[j])std::cout<<" "<<a+1<<","<<b+1;
        }
        std::cout<<" | "<<image.tri.size()<<" "<<image.words.size();
        std::cout << '\n';
    }
}
}  // namespace

int main() {
    for(n=3; n<=width; ++n){
        std::cout<<"width "<<n<<std::endl;
        build();
    }
    return 0;
}
