// Check the subset statement for the ASCII polyhedral maps produced by
// plantri -pc3a n. This tests the conclusion directly, without radial cycles.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Set = std::uint64_t;

Set bit(int i) { return Set{1} << i; }
int first(Set x) { return __builtin_ctzll(x); }

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

struct Map {
    int n;
    std::vector<std::vector<int>> rotation;
    std::vector<Set> neighbor, cofacial;
    Set vertices;

    Map(int order, const std::string &code)
        : n(order), rotation(n), neighbor(n), cofacial(n), vertices(bit(n) - 1) {
        std::istringstream input(code);
        std::string row;
        for (int i = 0; i < n; ++i) {
            require(bool(std::getline(input, row, ',')), "short rotation");
            require(row.size() >= 3, "degree below three");
            for (char c : row) {
                int j = c - 'a';
                require(0 <= j && j < n && j != i, "bad vertex");
                require(!(neighbor[i] & bit(j)), "repeated neighbor");
                neighbor[i] |= bit(j);
                rotation[i].push_back(j);
            }
        }
        require(!std::getline(input, row, ','), "extra rotation");
        std::vector<Set> darts = neighbor;
        int directed = 0, faces = 0;
        for (int i = 0; i < n; ++i) {
            directed += int(rotation[i].size());
            while (darts[i]) {
                int a = i, b = first(darts[i]);
                Set face = 0;
                do {
                    require((darts[a] & bit(b)) && !(face & bit(a)), "bad face");
                    darts[a] ^= bit(b);
                    face |= bit(a);
                    const auto &w = rotation[b];
                    auto it = std::find(w.begin(), w.end(), a);
                    require(it != w.end(), "asymmetric edge");
                    a = b;
                    b = (++it == w.end()) ? w.front() : *it;
                } while (a != i);
                ++faces;
                for (Set m = face; m; m &= m-1) cofacial[first(m)] |= face;
            }
        }
        require(n*2 + faces*2 == directed + 4, "Euler relation failed");
    }

    Set component(Set graph, int root) const {
        Set seen = bit(root), todo = seen;
        while (todo) {
            int v = first(todo);
            todo &= todo-1;
            Set fresh = neighbor[v] & graph & ~seen;
            seen |= fresh;
            todo |= fresh;
        }
        return seen;
    }

    bool check() const {
        // A site that works in S works in every smaller subset containing it.
        // Keep each possible last site fixed while deleting eligible others.
        // For any subset containing the last site, its first deletion provides
        // a valid choice distinct from that site.
        std::vector<std::vector<Set>> parts(n);
        for (int i = 0; i < n; ++i) {
            for (Set m = vertices & ~cofacial[i]; m;) {
                Set part = component(m, first(m));
                parts[i].push_back(part);
                m ^= part;
            }
        }
        for (int keep = 0; keep < n; ++keep) {
            Set S = vertices;
            while (S != bit(keep)) {
                bool erased = false;
                for (Set m = S & ~bit(keep); m; m &= m-1) {
                    int i = first(m);
                    int occupied = 0;
                    for (Set part : parts[i]) occupied += (part & S) != 0;
                    if (occupied <= 1) {
                        S ^= bit(i);
                        erased = true;
                        break;
                    }
                }
                if (!erased) return false;
            }
        }
        return true;
    }
};
} // namespace

int main() {
    int n;
    std::string graph;
    std::uint64_t count = 0;
    while (std::cin >> n) {
        require(4 <= n && n <= 26, "expected 4 to 26 sites");
        require(bool(std::cin >> graph), "missing rotation");
        if (!Map(n, graph).check()) {
            std::cerr << "failure: " << n << ' ' << graph << '\n';
            return 1;
        }
        ++count;
    }
    require(std::cin.eof() && count > 0, "empty or unreadable input");
    std::cout << "all subsets passed on " << count << " maps\n";
}
