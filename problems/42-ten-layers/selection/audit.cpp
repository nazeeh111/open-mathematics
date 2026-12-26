// Independent check after the physical h histories have been reconstructed.
// Extend partial rows to actual matchings instead of joining subhistories.
// Use the entire image of the first two layers, with a separate implementation
// of the partner tests and the prescribed-level logic.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int ports = 15;
using Row = std::array<int, ports>;
using Table = std::bitset<2048>;
using Values = std::array<Table, ports>;
using Counters = std::array<std::size_t, 2>;

void require(bool pass, const char* reason) {
    if (!pass) throw std::runtime_error(reason);
}

struct Problem {
    int n, h;
    Row third, fourth, fifth, sixth;
    Table level[ports+1], signal, one[2], zero[2];
    Values initial;
    std::set<std::string> recorded[2];
    std::uint64_t completed = 0, accepted = 0;

    Row read(const std::string& key, int offset, bool partial) const {
        Row r{};
        for (int i = 0; i < n; ++i) {
            char c = key.at(offset+i);
            if (partial && c == '-') r[i] = -1;
            else {
                r[i] = c - 'A';
                require(0 <= r[i] && r[i] < n, "port out of range");
            }
        }
        for (int i = 0; i < n; ++i)
            require(r[i] == -1 || r[r[i]] == i, "malformed matching");
        return r;
    }

    void opening(int width, const std::string& key) {
        n = width;
        require((n == 14 || n == 15) && int(key.size()) == 2*n, "width");
        auto first = read(key, 0, false), second = read(key, n, false);
        // Generate the words immediately after row one as a Cartesian product.
        std::vector<int> words{0};
        for (int i = 0; i < n; ++i) {
            int j = first[i];
            if (i > j) continue;
            int m = int(words.size());
            for (int k = 0; k < m; ++k) {
                int x = words[k] | (1<<j);
                words.push_back(x);
                if (i < j) words.push_back(x | (1<<i));
            }
        }
        for (int& x : words)
            for (int i = 0; i < n; ++i) {
                int j = second[i];
                if (i < j && (x >> i & 1) && !(x >> j & 1)) x ^= (1<<i) | (1<<j);
            }
        std::sort(words.begin(), words.end());
        words.erase(std::unique(words.begin(),words.end()),words.end());
        require(words.size() <= Table{}.size(), "truth table capacity");
        for (std::size_t j = 0; j < words.size(); ++j) {
            level[__builtin_popcount(unsigned(words[j]))].set(j);
            for (int i = 0; i < n; ++i)
                if (words[j] >> i & 1) initial[i].set(j);
        }
    }

    Values apply(Values v, const Row& row) const {
        for (int i = 0; i < n; ++i) {
            int j = row[i];
            if (i < j) {
                auto saved = v[i];
                v[i] &= v[j];
                v[j] |= saved;
            }
        }
        return v;
    }

    template<typename F>
    void extend(Row& r, int i, const F& visit) const {
        while (i < n && r[i] >= 0) ++i;
        if (i == n) {
            visit();
            return;
        }
        for (int j = i; j < n; ++j) {
            if (r[j] >= 0) continue;
            r[i] = j;
            r[j] = i;
            extend(r, i+1, visit);
            r[i] = r[j] = -1;
        }
    }

    // Any value available at an unused port of the fifth row is allowed
    // as a leaf of a depth-two formula. Ignore port identities thereafter.
    // The sibling of h becomes available one layer later.
    bool partner(int index, const Table& g, int pos, const Row& f,
                 const Values& y4, const Values& y5) const {
        // At six total zeroes the lower child equals g. Its next partner
        // must give the opposite bit. Two more levels follow from the
        // all-low and all-high settings of the three fixed inputs.
        Table boundary = level[10+index]; // one fixed low gives five free zeroes
        Table need_one = level[12] | (boundary & ~g);
        Table need_zero = (level[9] & signal) | (boundary & g) | level[6+index];
        if ((need_one & need_zero).any()) return false;
        const auto relevant = need_one | need_zero;
        std::vector<Table> inputs;
        for (int i = 0; i < n; ++i) {
            if (i == pos || sixth[i] >= 0) continue;
            inputs.push_back(y5[i] & relevant);
            if (f[i] >= 0) continue;
            for (int j = i+1; j < n; ++j) {
                if (f[j] >= 0) continue;
                inputs.push_back((y4[i] | y4[j]) & relevant);
                inputs.push_back((y4[i] & y4[j]) & relevant);
            }
        }
        std::vector<Table> down, up;
        // Repeated terms are common. If a smaller error set is already
        // present then it can serve in place of the new operand.
        auto disjoint = [](std::vector<Table>& errors, const Table& error) {
            if (error.none()) return true;
            for (const auto& t : errors) {
                if ((t & error).none()) return true;
                if ((t & ~error).none()) return false;
            }
            errors.push_back(error);
            return false;
        };
        auto push = [&](const Table& x) {
            if ((x & need_one) == need_one && disjoint(down,x & need_zero)) return true;
            if ((x & need_zero).none() && disjoint(up,~x & need_one)) return true;
            return false;
        };
        if (push(y5[h] | y5[sixth[h]])) return true;
        for (std::size_t i = 0; i < inputs.size(); ++i) {
            if (push(inputs[i])) return true;
            for (std::size_t j = 0; j < i; ++j)
                if (push(inputs[i] & inputs[j]) || push(inputs[i] | inputs[j]))
                    return true;
        }
        return false;
    }

    // For comparing counts, strip decisions that do not contribute to g or h.
    std::string label(int pos, const Row& r, const Row& s, const Row& f) const {
        int seen = (1 << pos) | (1 << h) | (1 << sixth[h]);
        std::string result(1,char('A'+pos));
        for (const Row* row : {&f, &s, &r}) {
            for (int i = 0; i < n; ++i)
                if (seen >> i & 1) {
                    int j = (*row)[i];
                    require(j >= 0, "missing source");
                    seen |= 1<<j;
                }
            for (int i = 0; i < n; ++i)
                result += (seen >> i & 1) ? char('A'+(*row)[i]) : '-';
        }
        return result;
    }

    void test(const Row& r, const Row& s, const Row& f,
              const Values& y4, const Values& y5, int i, const Table& v) {
        for (int k = 0; k < (n == 15 ? 2 : 1); ++k) {
            if ((v & zero[k]).any() || (~v & one[k]).any()) continue;
            require(n == 15, "unexpected fourteen-wire companion");
            ++accepted;
            recorded[k].insert(label(i,r,s,f));
            // Test EVERY completion, even if its label was already recorded.
            require(!partner(k,v,i,f,y4,y5), "unexcluded lower partner");
        }
    }

    Counters run(int pos, const std::string& code) {
        h = pos-1;
        require(h >= 0 && h < n && int(code.size()) == 4*n, "history width");
        third = read(code, 0, true);
        fourth = read(code, n, true);
        fifth = read(code, 2*n, true);
        sixth = read(code, 3*n, true);
        require(h < sixth[h], "last minimum");
        for (auto& seen : recorded) seen.clear();
        auto y = apply(apply(apply(initial,third),fourth),fifth);
        signal = y[h] & y[sixth[h]];
        for (int k = 0; k <= 5; ++k)
            require((level[k] & signal).none() && (level[n-k] & ~signal).none(),
                    "signal level");
        require((level[6]&signal).any() && (level[n-6]&~signal).any(), "cost equality");
        if (n == 14) {
            zero[0] = level[6] & signal;
            one[0] = level[8] & ~signal;
        } else {
            zero[0] = (level[6] & signal) | level[1];
            one[0] = level[8] & ~signal;
            zero[1] = level[7] & signal;
            one[1] = (level[9] & ~signal) | level[14];
        }
        auto r = third, s = fourth, f = fifth;
        extend(r,0,[&](){
            auto y3 = apply(initial,r);
            extend(s,0,[&](){
                ++completed;
                auto y4 = apply(y3,s);
                auto y5 = apply(y4,fifth);
                require(signal == (y5[h] & y5[sixth[h]]), "changed selector");
                // Reject a minimum if a parent is zero at a required one.
                // Reject a maximum if a parent is one at a required zero.
                int may_min[ports]{}, may_max[ports]{};
                for (int i = 0; i < n; ++i) if (fifth[i] < 0) {
                    for (int k = 0; k < (n == 14 ? 1 : 2); ++k) {
                        if ((~y4[i] & one[k]).none()) may_min[i] |= 1 << k;
                        if ((y4[i] & zero[k]).none()) may_max[i] |= 1 << k;
                    }
                }
                for (int i = 0; i < n; ++i) {
                    if (sixth[i] >= 0) continue;
                    if (fifth[i] >= 0) {
                        test(r,s,f,y4,y5,i,y5[i]);
                        continue;
                    }
                    if (may_min[i] & may_max[i]) {
                        f[i] = i;
                        test(r,s,f,y4,y5,i,y4[i]);
                        f[i] = -1;
                    }
                    for (int j = i+1; j < n; ++j) if (f[j] == -1) {
                        bool low = may_min[i] & may_min[j];
                        bool high = may_max[i] & may_max[j];
                        if (!low && !high) continue;
                        f[i] = j;
                        f[j] = i;
                        y5[i] = y4[i] & y4[j];
                        y5[j] = y4[i] | y4[j];
                        if (low) test(r,s,f,y4,y5,i,y5[i]);
                        if (high) test(r,s,f,y4,y5,j,y5[j]);
                        y5[i] = y4[i];
                        y5[j] = y4[j];
                        f[i] = f[j] = -1;
                    }
                }
            });
        });
        return {recorded[0].size(), recorded[1].size()};
    }
};
}

int main() {
    std::string tag, key;
    int width, count;
    while (std::cin >> tag) {
        require(bool(std::cin >> width >> key >> count) && count >= 0, "group");
        Problem p;
        p.opening(width,key);
        Counters totals{};
        for (int i = 0; i < count; ++i) {
            std::string history;
            int pos;
            std::size_t a,b;
            require(bool(std::cin >> pos >> history >> a >> b), "record");
            auto c = p.run(pos,history);
            require(c[0] == a && c[1] == b, "companion count");
            totals[0] += a;
            totals[1] += b;
        }
        std::cout << tag << ' ' << count << ' ' << totals[0] << ' ' << totals[1]
                  << ' ' << p.completed << ' ' << p.accepted << std::endl;
    }
    require(std::cin.eof(), "truncated record");
}
