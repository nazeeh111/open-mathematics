// Preorder certificate generator. Only the independent scalar verifier
// has to be trusted for coverage of these trees.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int N = 13, D = 6;
using Word = unsigned;
using Trace = std::array<Word, D+1>;
Word bit(int i) { return Word(1) << i; }
int first(Word x) { return __builtin_ctz(x); } // nonempty
int pop(Word x) { return __builtin_popcount(x); }
void require(bool b) {
    if (!b) throw std::runtime_error("bad generator state");
}
void emit(Word x) {
    std::cout.put(char(x & 255));
    std::cout.put(char(x >> 8));
}

struct Layer {
    Word used = 0, partner[N]{}, banned[N]{};
    void add(int i, int j) {
        require(i < j && j < N && !((bit(i) | bit(j)) & used) && !(banned[i] & bit(j)));
        used |= bit(i) | bit(j);
        partner[i] = bit(j);
    }
    void drop(int i, int j) {
        require(partner[i] == bit(j));
        used ^= bit(i) | bit(j);
        partner[i] = 0;
    }
    Word run(Word x) const {
        for (int i = 0; i < N; ++i)
            if (partner[i] && (x & bit(i)) && !(x & partner[i])) x ^= bit(i) | partner[i];
        return x;
    }
};

struct Square {
    Word x, a, b, c;
    std::array<int,5> order;
};
struct Option { int t, i, j; bool fixed; };
struct Task {
    int n, l, h;
    Word full, high, mid;
    Layer layer[D];
    std::vector<Trace> path;
    std::vector<Square> tests;

    // A 16-character code specifies exactly the first two layers.
    // A 48-character code specifies the active part on eight unrestricted
    // inputs. Comparisons dormant on this subfamily remain optional.
    void start(const std::string& key, int left, int right, const std::vector<int>& masks) {
        l = left; h = right; n = 8+l+h;
        require(8 <= n && n <= N);
        full = bit(n)-1;
        mid = bit(l+8)-bit(l);
        high = bit(n)-bit(l+8);
        path.resize(bit(n));
        int locked = n == 8 ? 2 : D;
        require(int(key.size()) == 8*locked);
        for (int t = 0; t < locked; ++t) {
            for (int i = 0; i < 8; ++i) {
                int j = key[t*8+i]-'0';
                require(0 <= j && j < 8 && key[t*8+j]-'0' == i);
                if (i < j) layer[t].add(i+l,j+l);
            }
            if (n == 8) layer[t].used = full;
        }
        std::vector<bool> known(bit(n));
        for (int i = 0; i <= n; ++i) {
            Word x = bit(n)-bit(i);
            known[x] = true;
            path[x].fill(x);
        }
        if (n > 8) {
            for (Word z = 0; z < 256; ++z) {
                Word x = high | (z << l), y = x;
                path[x][0] = x;
                known[x] = true;
                for (int t = 0; t < D; ++t) {
                    for (Word b = y & mid & ~layer[t].used; b; b &= b-1) {
                        int i = first(b);
                        layer[t].banned[i] |= mid & ~y & ~(bit(i+1)-1);
                    }
                    path[x][t+1] = y = layer[t].run(y);
                }
                require(y == bit(n)-bit(n-pop(x)));
            }
        }
        for (Word x = 0; x <= full; ++x) {
            if (known[x]) continue;
            Word low_change = x & (bit(l)-1), high_change = (high ^ (x & high)) >> (l+8);
            Word u = 0, v = 0;
            int rank = 0;
            for (int i = 0; i < l; ++i) if (low_change & bit(l-1-i)) {
                u |= masks[i];
                rank = std::max(rank, h ? 2*i+1 : i+1);
            }
            for (int i = 0; i < h; ++i) if (high_change & bit(i)) {
                v |= masks[l+i];
                rank = std::max(rank, l ? 2*i+2 : i+1);
            }
            Word c = (x & mid) >> l;
            if ((u & ~c) || (v & c)) continue;
            // The fifth arm may change only when the first changes.
            if (h == 5 && (high_change & 16) && !(high_change & 1)) continue;
            if (l == 5 && (low_change & 1) && !(low_change & 16)) continue;
            int a = first(x), b = 31-__builtin_clz(x ^ full);
            require(a < b);
            int count = pop(low_change)+pop(high_change);
            int cost = !low_change ? pop(c) : !high_change ? 8-pop(c) : b-a;
            if (!cost) { count = 0; cost = b-a; }
            std::array<int,5> order{rank,count,cost,b-a,int(x)};
            if (n == 8) order = {b,b-a,int(x),0,0};
            tests.push_back({x,x^bit(a),x^bit(b),x^bit(a)^bit(b),order});
        }
        std::sort(tests.begin(), tests.end(), [](auto& a, auto& b){return a.order < b.order;});
        for (auto& w : tests) {
            require(known[w.a] && known[w.b] && known[w.c] && !known[w.x]);
            known[w.x] = true;
        }
    }

    void search(std::size_t k) {
        while (k < tests.size()) {
            const auto& w = tests[k++];
            const auto& a = path[w.a];
            const auto& b = path[w.b];
            const auto& c = path[w.c];
            Option next[D];
            int len = 0;
            for (int t = 0; t < D; ++t) {
                Word pair = b[t]^a[t];
                require(pop(pair) == 2);
                int i = first(pair), j = first(pair & (pair-1));
                const auto& r = layer[t];
                if (r.partner[i] == bit(j)) {
                    next[len++] = {t,i,j,true};
                    break;
                }
                if (!(r.used & pair) && !(r.banned[i] & bit(j)))
                    next[len++] = {t,i,j,false};
            }
            auto fill = [&](int t) {
                for (int s = 0; s <= D; ++s)
                    path[w.x][s] = c[s] ^ (s <= t ? a[s]^b[s] : 0);
            };
            if (len == 1 && next[0].fixed) {
                fill(next[0].t);
                continue;
            }
            emit(w.x);
            for (int p = 0; p < len; ++p) {
                auto [t,i,j,fixed] = next[p];
                if (!fixed) layer[t].add(i,j);
                fill(t);
                search(k);
                if (!fixed) {
                    layer[t].drop(i,j);
                    layer[t].banned[i] |= bit(j);
                }
            }
            for (int p = 0; p < len; ++p) {
                auto [t,i,j,fixed] = next[p];
                if (!fixed) layer[t].banned[i] ^= bit(j);
            }
            return;
        }
        emit(65535);
    }
};
}

int main(int argc, char** argv) {
    require(argc == 2);
    std::ifstream cases(argv[1]);
    require(bool(cases));
    int l, h;
    std::string key;
    while (cases >> key) {
        require(bool(cases >> l >> h) && l >= 0 && h >= 0 && l+h <= 5);
        std::vector<int> masks(l+h);
        for (int& m : masks) require(bool(cases >> m) && m > 0 && m < 256);
        Task task;
        task.start(key,l,h,masks);
        task.search(0);
    }
    require(cases.eof() && std::cout.good());
}
