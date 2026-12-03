// Enumerate seven-, eight-, or nine-element sets dependent in all three factor lists.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <unordered_set>
#include <vector>

struct Ternary {
    unsigned one = 0, two = 0;
    Ternary negative() const {return {two, one};}
    Ternary operator+(Ternary y) const {
        return {(one & ~(y.one | y.two)) | (y.one & ~(one | two)) | (two & y.two),
                (two & ~(y.one | y.two)) | (y.two & ~(one | two)) | (one & y.one)};
    }
};

using Basis = std::array<Ternary, 16>;
std::array<std::array<Ternary, 3>, 48> factors;
std::array<Basis, 3> bases;
std::array<int, 9> selected;
int width = 7;
unsigned long long checked = 0, exceptions = 0;

// Return the new pivot position, or -1 for a dependent extension.
int insert(Basis &basis, Ternary x, bool store) {
    while (x.one | x.two) {
        int pivot = 31 - __builtin_clz(x.one | x.two);
        if (x.two >> pivot) x = x.negative();
        auto y = basis[pivot];
        if (!(y.one | y.two)) {
            if (store) basis[pivot] = x;
            return pivot;
        }
        x = x + y.negative();
    }
    return -1;
}

void enumerate(int depth, int first, unsigned active) {
    for (int t = first; t <= 48 - (width-depth); ++t) {
        selected[depth] = t;
        unsigned next = active;
        std::array<int, 3> pivots = {-1,-1,-1};
        for (int a = 0; a < 3; ++a) {
            if (!(active & (1u << a))) continue;
            pivots[a] = insert(bases[a], factors[t][a], depth + 1 < width);
            if (pivots[a] < 0) next &= ~(1u << a);
            else if (depth + 1 == width) break;
        }
        if (depth + 1 == width) {
            ++checked;
            if (!next) {
                ++exceptions;
                for (int j = 0; j < width; ++j) std::cout << selected[j] << ' ';
                std::cout << '\n';
            }
        } else {
            enumerate(depth+1, t+1, next);
            for (int a = 0; a < 3; ++a)
                if (pivots[a] >= 0) bases[a][pivots[a]] = {};
        }
    }
}

using Support = std::uint64_t;

bool read_nine(std::istream &input, std::array<int, 9> &slots) {
    if (!(input >> slots[0])) return false;
    if (slots[0] < 0 || slots[0] > 39)
        throw std::runtime_error("Invalid nine-slot support");
    for (int j = 1; j < 9; ++j)
        if (!(input >> slots[j]) || slots[j] <= slots[j-1] || slots[j] >= 48)
            throw std::runtime_error("Invalid nine-slot support");
    return true;
}

Support mask(const std::array<int, 9> &slots, int count) {
    Support result = 0;
    for (int j = 0; j < count; ++j) result |= Support(1) << slots[j];
    return result;
}

bool rank_at_most_eight(Support support) {
    for (int axis = 0; axis < 3; ++axis) {
        Basis local{};
        int count = 0;
        for (Support todo = support; todo; todo &= todo-1) {
            int term = __builtin_ctzll(todo);
            if (insert(local, factors[term][axis], true) >= 0 && ++count > 8)
                return false;
        }
    }
    return true;
}

int apriori(const char *path) {
    std::ifstream input(path);
    if (!input) throw std::runtime_error("Cannot open nine-slot census");
    std::unordered_set<Support> supports;
    std::array<int, 9> slots{}, previous{};
    while (read_nine(input, slots)) {
        if ((!supports.empty() && slots <= previous) ||
            !supports.insert(mask(slots, 9)).second)
            throw std::runtime_error("Nine-slot census must be strictly lexicographic");
        previous = slots;
    }
    if (!input.eof()) throw std::runtime_error("Invalid nine-slot census");
    input.clear();
    input.seekg(0);
    std::uint64_t joins = 0, surviving = 0;
    Support prefix = 0;
    std::vector<int> suffixes;
    auto join_group = [&]() {
        for (std::size_t i = 0; i < suffixes.size(); ++i) {
            for (std::size_t j = i + 1; j < suffixes.size(); ++j) {
                ++joins;
                Support candidate = prefix | (Support(1) << suffixes[i]) |
                                             (Support(1) << suffixes[j]);
                bool contains_all = true;
                for (Support remaining = prefix; remaining; remaining &= remaining-1) {
                    Support bit = remaining & -remaining;
                    if (!supports.count(candidate ^ bit)) {
                        contains_all = false;
                        break;
                    }
                }
                if (!contains_all) continue;
                if (!rank_at_most_eight(candidate))
                    throw std::runtime_error("Ten-slot rank disagrees with Apriori");
                ++surviving;
                for (Support todo = candidate; todo; todo &= todo-1)
                    std::cout << __builtin_ctzll(todo) << ' ';
                std::cout << '\n';
            }
        }
    };
    while (read_nine(input, slots)) {
        Support next = mask(slots, 8);
        if (next != prefix) {
            join_group();
            suffixes.clear();
            prefix = next;
        }
        suffixes.push_back(slots.back());
    }
    join_group();
    std::cerr << supports.size() << " nine-slot supports, " << joins
              << " joins, " << surviving << " ten-slot supports\n";
    return 0;
}

int main(int argc, char **argv) {
    bool ten = argc == 3 && std::string_view(argv[1]) == "--ten";
    if (ten) width = 10;
    else if (argc == 2 && std::string_view(argv[1]) == "8") width = 8;
    else if (argc == 2 && std::string_view(argv[1]) == "9") width = 9;
    else if (argc != 1 && !(argc == 2 && std::string_view(argv[1]) == "7")) {
        std::cerr << "Usage: seven [7|8|9] or seven --ten NINE_SUPPORTS\n";
        return 1;
    }
    std::ios::sync_with_stdio(false);
    for (auto &term : factors) for (auto &v : term)
        if (!(std::cin >> v.one >> v.two) ||
            (v.one & v.two) || ((v.one | v.two) >> 16)) return 1;
    if (ten) return apriori(argv[2]);
    enumerate(0, 0, 7);
    std::cerr << checked << " subsets, " << exceptions << " exceptions\n";
    unsigned long long expected = 1;
    for (int i = 1; i <= width; ++i) expected = expected * (49-i) / i;
    return checked == expected ? 0 : 1;
}
