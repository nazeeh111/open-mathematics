// Independent selector and sign audit for the two supplied length-4p families.
// C++17; requires unsigned __int128. No Python implementation is called.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <stdexcept>
#include <utility>
#include <vector>

using Bits = __uint128_t;

Bits bit(int j) { return Bits(1) << j; }

int population(Bits value) {
    return __builtin_popcountll(uint64_t(value)) +
           __builtin_popcountll(uint64_t(value >> 64));
}

int firstBit(Bits value) {
    auto low = uint64_t(value);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(uint64_t(value >> 64));
}

// Low-column pivots and descending back substitution, independently implemented.
class Linear {
    std::array<Bits, 128> rows{};
    std::array<bool, 128> right{};
    int variables;

public:
    bool consistent = true;

    explicit Linear(int count) : variables(count) {}

    void add(Bits coefficients, bool rhs) {
        while (coefficients) {
            int pivot = firstBit(coefficients);
            if (!rows[pivot]) {
                rows[pivot] = coefficients;
                right[pivot] = rhs;
                return;
            }
            coefficients ^= rows[pivot];
            rhs ^= right[pivot];
        }
        if (rhs) consistent = false;
    }

    Bits extend(Bits assignment, bool affine) const {
        for (int j = variables - 1; j >= 0; --j) {
            if (rows[j] &&
                ((population(assignment & rows[j]) & 1) ^ (affine && right[j]))) {
                assignment ^= bit(j);
            }
        }
        return assignment;
    }

    std::vector<Bits> generators() const {
        std::vector<Bits> result;
        for (int j = 0; j < variables; ++j) {
            if (!rows[j]) result.push_back(extend(bit(j), false));
        }
        return result;
    }
};

bool regularBlocks(const std::vector<bool>& row) {
    int n = row.size();
    for (int length = 1; length <= n / 2; ++length) {
        if ((n / 2) % length) continue;
        bool match = true;
        for (int j = 0; j < n; ++j) {
            if (row[j] != ((j / length) % 2 == 0)) {
                match = false;
                break;
            }
        }
        if (match) return true;
    }
    return false;
}

std::string show(const std::vector<bool>& row) {
    std::string result;
    for (bool value : row) result += value ? '1' : '0';
    return result;
}

// Substitute T[j]=t[j], T[n-1-j]=1+t[j], 0<=j<n/2, into
// the ordinary F2 polynomial equation S*T=J_n*(S intersection T).
// Accumulate its coefficients directly, independently of the lag-parity method.
Linear partitionEquations(int n, const std::vector<int>& positions) {
    int m = n / 2;
    std::vector<Bits> coefficients(2 * n);
    std::vector<bool> rhs(2 * n);
    std::vector<Bits> difference(2 * n);
    std::vector<bool> rhsDifference(2 * n);
    for (int i : positions) {
        // Ordinary product S*T.
        for (int j = 0; j < m; ++j) {
            coefficients[i + j] ^= bit(j);
            coefficients[i + n - 1 - j] ^= bit(j);
            rhs[i + n - 1 - j] = !rhs[i + n - 1 - j];
        }
        // Each selected coefficient of S intersection T contributes an
        // interval of n coefficients after multiplication by J_n.
        int variable = std::min(i, n - 1 - i);
        difference[i] ^= bit(variable);
        difference[i + n] ^= bit(variable);
        if (i >= m) {
            rhsDifference[i] = !rhsDifference[i];
            rhsDifference[i + n] = !rhsDifference[i + n];
        }
    }
    Bits running = 0;
    bool runningRhs = false;
    for (int k = 0; k <= 2 * n - 2; ++k) {
        running ^= difference[k];
        runningRhs ^= rhsDifference[k];
        coefficients[k] ^= running;
        rhs[k] = rhs[k] ^ runningRhs;
    }
    Linear equations(m);
    equations.add(bit(0), true); // Normalize T(0)=1.
    for (int k = 2 * n - 2; k >= 0; --k) {
        equations.add(coefficients[k], rhs[k]);
        if (!equations.consistent) break;
    }
    return equations;
}

struct Edge {
    int first;
    int second;
};

struct Answer {
    std::string status;
    int dimension;
    Bits signs = 0;
    int failingLag = 0;
    int correlation = 0;
};

Answer signLift(int n, const std::vector<int>& positions, Bits partition, int limit) {
    int m = positions.size();
    Linear equations(m);
    bool alternatingPinned = false;
    for (int part = 0; part < 2; ++part) {
        int anchor = -1;
        for (int j = 0; j < m; ++j) {
            if (bool(partition & bit(j)) != bool(part)) continue;
            if (anchor < 0) {
                anchor = j;
                equations.add(bit(j), false);
            } else if (!alternatingPinned && ((positions[j] - positions[anchor]) & 1)) {
                equations.add(bit(j), false);
                alternatingPinned = true;
            }
        }
    }

    std::vector<std::vector<Edge>> edges(n);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (bool(partition & bit(i)) == bool(partition & bit(j))) {
                edges[positions[j] - positions[i]].push_back({i, j});
            }
        }
    }
    for (int lag = n - 1; lag > 0; --lag) {
        auto count = edges[lag].size();
        if (count % 2) return {"parity", -1};
        Bits coefficients = 0;
        for (auto edge : edges[lag]) coefficients ^= bit(edge.first) | bit(edge.second);
        equations.add(coefficients, (count / 2) % 2);
        if (!equations.consistent) return {"parity", -1};
    }

    auto generators = equations.generators();
    int dimension = generators.size();
    if (dimension > limit) return {"unknown", dimension};
    Bits signs = equations.extend(0, true);
    int failingLag = 0, correlation = 0;
    for (uint64_t index = 0; index < (uint64_t(1) << dimension); ++index) {
        if (index) signs ^= generators[__builtin_ctzll(index)];
        bool valid = true;
        for (int lag = 1; lag < n; ++lag) {
            int sum = 0;
            for (auto edge : edges[lag]) {
                sum += bool(signs & bit(edge.first)) == bool(signs & bit(edge.second)) ? 1 : -1;
            }
            if (sum) {
                failingLag = lag;
                correlation = sum;
                valid = false;
                break;
            }
        }
        if (valid) return {"sat", dimension, signs};
    }
    return {"unsat", dimension, signs, failingLag, correlation};
}

void selfTest() {
    int cases = 0;
    for (int n = 1; n <= 6; ++n) {
        int configurations = 1;
        for (int j = 0; j < n; ++j) configurations *= 3;
        for (int code = 0; code < configurations; ++code) {
            int value = code;
            std::vector<int> positions;
            Bits partition = 0;
            for (int j = 0; j < n; ++j) {
                int label = value % 3;
                value /= 3;
                if (label == 2) partition |= bit(positions.size());
                if (label) positions.push_back(j);
            }
            bool brute = false;
            for (unsigned signs = 0; signs < (1u << positions.size()); ++signs) {
                std::vector<int> sums(n);
                for (int i = 0; i < int(positions.size()); ++i) {
                    for (int j = i + 1; j < int(positions.size()); ++j) {
                        if (bool(partition & bit(i)) == bool(partition & bit(j))) {
                            sums[positions[j] - positions[i]] +=
                                ((signs >> i) & 1) == ((signs >> j) & 1) ? 1 : -1;
                        }
                    }
                }
                if (std::all_of(sums.begin(), sums.end(), [](int x) { return x == 0; })) {
                    brute = true;
                    break;
                }
            }
            if ((signLift(n, positions, partition, 24).status == "sat") != brute) {
                std::cerr << "Self-test failed: " << n << ' ' << code << '\n';
                std::exit(2);
            }
            ++cases;
        }
    }
    std::cout << "selftest " << cases << " cases passed\n" << std::flush;
}

// Decode the canonical low-bit-first masks emitted by the odd-fold audit.
std::vector<bool> parseHex(const std::string& text, int width) {
    if (text.size() < 3 || text.substr(0, 2) != "0x" ||
        text.size() - 2 > size_t((width + 3) / 4))
        throw std::invalid_argument("expected a hexadecimal selector");
    std::vector<bool> result(width);
    int offset = 0;
    for (auto pos = text.size(); pos > 2; --pos) {
        char ch = text[pos - 1];
        int digit = ch >= '0' && ch <= '9' ? ch - '0' :
                    ch >= 'a' && ch <= 'f' ? ch - 'a' + 10 : -1;
        if (digit < 0) throw std::invalid_argument("invalid hexadecimal digit");
        for (int j = 0; j < 4; ++j, ++offset) {
            if (!(digit & (1 << j))) continue;
            if (offset >= width) throw std::invalid_argument("selector exceeds width");
            result[offset] = true;
        }
    }
    return result;
}

int verifyFoldSigns(int n, int limit) {
    if (n < 6 || n > 130 || n % 4 != 2 || limit < 0 || limit > 40) return 2;
    uint64_t seed;
    std::string left, right;
    std::map<std::string, uint64_t> counts;
    while (std::cin >> seed) {
        if (!(std::cin >> left >> right)) return 2;
        auto s = parseHex(left,n), t = parseHex(right,n);
        std::vector<int> positions;
        Bits partition = 0;
        if (!s[0] || !t[0]) return 2;
        for (int i = 0; i < n; ++i) {
            int mirror = n - 1 - i;
            if (s[i] == s[mirror] || t[i] == t[mirror]) return 2;
            if (s[i]) {
                if (!t[i]) partition |= bit(positions.size());
                positions.push_back(i);
            }
        }
        auto result = signLift(n,positions,partition,limit);
        ++counts[result.status];
        std::cout << seed << ' ' << left << ' ' << right << ' ' << result.status
                  << ' ' << result.dimension << '\n';
    }
    if (!std::cin.eof()) return 2;
    for (auto [status, count] : counts) std::cerr << status << ' ' << count << '\n';
    return counts["unknown"] ? 1 : 0;
}

int main(int argc, char** argv) {
    if (argc == 4 && std::string(argv[1]) == "--signs") {
        return verifyFoldSigns(std::stoi(argv[2]), std::stoi(argv[3]));
    }
    int n = argc > 1 ? std::stoi(argv[1]) : 116;
    int limit = argc > 2 ? std::stoi(argv[2]) : 24;
    if ((n != 116 && n != 148) || limit < 0 || limit > 30) {
        std::cerr << "Usage: check4p [116|148] [sign-dimension-limit: 0..30]\n";
        return 2;
    }
    selfTest();
    int p = n / 4;
    std::map<std::string, uint64_t> counts;
    std::map<std::pair<int, int>, uint64_t> spaces, signs;
    for (int family = 0; family < 2; ++family) {
        for (unsigned seed = 1; seed < (1u << ((p + 1) / 2)); seed += 2) {
            std::vector<bool> selector(n);
            for (int j = 0; j < p; ++j) {
                bool a = j <= p / 2 ? ((seed >> j) & 1)
                                         : (((seed >> (p - 1 - j)) & 1) ^ (family && (j & 1)));
                bool b = a ^ (family ? bool(j & 1) : true);
                selector[j] = a;
                selector[j + p] = b;
                selector[j + 2 * p] = a ^ bool(family);
                selector[j + 3 * p] = b ^ bool(family);
            }
            ++counts["S_total"];
            if (regularBlocks(selector)) {
                ++counts["S_block_skipped"];
                continue;
            }
            std::vector<int> positions;
            for (int j = 0; j < n; ++j) {
                if (selector[j]) positions.push_back(j);
                if (selector[j] == selector[n - 1 - j]) {
                    std::cerr << "Invalid input selector\n";
                    return 2;
                }
            }
            auto equations = partitionEquations(n, positions);
            if (!equations.consistent) {
                ++counts["S_no_T"];
                continue;
            }
            auto generators = equations.generators();
            int dimension = generators.size();
            ++spaces[{family, dimension}];
            if (dimension > 24) {
                ++counts["T_space_unknown"];
                continue;
            }
            Bits firstHalfT = equations.extend(0, true);
            for (uint64_t index = 0; index < (uint64_t(1) << dimension); ++index) {
                if (index) firstHalfT ^= generators[__builtin_ctzll(index)];
                ++counts["T_total"];
                std::vector<bool> t(n);
                for (int j = 0; j < n / 2; ++j) {
                    t[j] = firstHalfT & bit(j);
                    t[n - 1 - j] = !t[j];
                }
                Bits partition = 0;
                for (int j = 0; j < int(positions.size()); ++j) {
                    if (!t[positions[j]]) partition |= bit(j);
                }
                if (regularBlocks(t)) {
                    ++counts["T_block_skipped"];
                    continue;
                }
                auto answer = signLift(n, positions, partition, limit);
                ++counts[answer.status];
                ++signs[{family, answer.dimension}];
                if (answer.status != "parity") {
                    std::vector<bool> signRow(n);
                    for (int j = 0; j < int(positions.size()); ++j) {
                        signRow[positions[j]] = answer.signs & bit(j);
                    }
                    std::cout << answer.status << " family=" << family
                              << " dimension=" << answer.dimension
                              << " S=" << show(selector) << " T=" << show(t)
                              << " signs=" << show(signRow)
                              << " failing_lag=" << answer.failingLag
                              << " correlation=" << answer.correlation << '\n';
                }
            }
        }
        std::cout << "completed_family " << family << '\n' << std::flush;
    }
    for (auto [key, count] : counts) std::cout << key << ' ' << count << '\n';
    for (auto [key, count] : spaces) {
        std::cout << "selector_space family=" << key.first << " dimension=" << key.second
                  << " count=" << count << '\n';
    }
    for (auto [key, count] : signs) {
        std::cout << "sign_space family=" << key.first << " dimension=" << key.second
                  << " count=" << count << '\n';
    }
}
