// Exhaustive physical replay of the long-overlap examples. C++17.
// Input is a three-pass seed from padding.py --stream. The checker
// visits every physical cell of each expanded order. There is no solver.
#include <array>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using std::uint32_t;
using std::uint64_t;

static void require(bool p, const char *what) {
    if (!p) throw std::runtime_error(what);
}

struct Cell {
    uint32_t row, col;
    bool operator==(Cell b) const { return row == b.row && col == b.col; }
};

// For a repeated block the columns are relative to one aligned pass.
// Otherwise the cells already use full physical coordinates.
struct Block {
    int dir;
    std::vector<Cell> cells;
    bool operator==(const Block &b) const { return dir == b.dir && cells == b.cells; }
};

struct Map {
    uint32_t seed, first, last, width, stop, cut, edge, power, d, n, passes;
    std::string bits;

    Map() {
        uint32_t u, v;
        std::cin >> seed >> first >> last >> cut >> u >> v >> power >> d >> n >> passes;
        require(std::cin && seed < 0x80000000u / 3 && first > 0 && first < last &&
                last < cut && cut < seed && (last-first)%3 == 0, "seed dimensions");
        width = (last-first)/3;
        require(width > 0 && width%2 == 0 && first%2 == 0 && d >= 3 && d%2 == 1 &&
                n < 0x80000000u / 3 && n == seed + uint64_t(d-3)*width, "expanded dimensions");
        stop = last + (d-3)*width;
        cut += (d-3)*width;
        require(u >= 2*seed+last && u+1 == v && v < 3*seed, "exceptional edge");
        edge = u - 2*seed + (d-3)*width;
        require(edge%2 == 1 && power >= 2, "page or exponent");
        uint64_t outside = first + n - stop;
        uint64_t vpow = 1;
        for (uint32_t i=0; i<power; ++i) {
            vpow *= outside;
            require(vpow <= n, "overlap is too short");
        }
        std::cin >> bits;
        require(bits.size() == 5ull*seed-3 && bits.find_first_not_of("01") == std::string::npos,
                "invalid raw labels");
    }

    // An odd run consists of copies of a forward and a reflected pass,
    // then its final forward pass. The final outgoing joins use that
    // third copy of the seed, never an internal join of the run.
    uint32_t source(uint32_t c) const {
        if (c < first) return c;
        if (c >= stop-width) return c-(d-3)*width;
        return first+(c-first)%(2*width);
    }
    bool east(uint32_t r, uint32_t c) const {
        size_t j = size_t(r)*(2*seed-1) + (r==2 ? 1 : 2)*source(c);
        return bits[j] == '1';
    }
    bool south(uint32_t r, uint32_t c) const {
        size_t j = size_t(r)*(2*seed-1) + 2*source(c) + (c+1 < n);
        return bits[j] == '1';
    }
    int arm(Cell x) const {
        if (x.col < first || x.col >= last) return -1;
        return int((x.col-first)/width);
    }
    Cell aligned(Cell x) const {
        uint32_t pos = (x.col-first)%width;
        return {x.row, arm(x) == 1 ? width-1-pos : pos};
    }

    std::vector<Block> read_order() const {
        uint32_t size;
        std::cin >> size;
        require(std::cin && size <= 3*seed, "bad seed size");
        std::vector<Cell> word;
        for (uint32_t i=0; i<size; ++i) {
            uint32_t id;
            std::cin >> id;
            require(std::cin && id < 3*seed, "bad seed cell");
            word.push_back({id/seed, id%seed});
        }
        std::vector<Block> parts;
        for (uint32_t j=0; j<size;) {
            auto x = word[j];
            int a = arm(x);
            if (a < 0) {
                if (x.col >= last) x.col += (d-3)*width;
                parts.push_back({0, {x}});
                ++j;
                continue;
            }
            require(a == 0 || a == 2, "first member of run");
            Block b{a == 0 ? 1 : -1, {}};
            while (j<size && arm(word[j]) == a) b.cells.push_back(aligned(word[j++]));
            require(b.cells.size() == 1 || b.cells.size() == 3, "bad run group length");
            for (int h=1; h<=2; ++h) {
                for (auto p : b.cells) {
                    require(j<size && arm(word[j]) == a+h*b.dir && aligned(word[j]) == p,
                            "inconsistent run copies");
                    ++j;
                }
            }
            parts.push_back(std::move(b));
        }
        return parts;
    }
};

struct Check {
    const Map &m;
    uint32_t lo, hi;
    bool exceptional, flip;
    std::vector<uint64_t> seen;
    std::array<std::vector<uint32_t>,4> pending;
    uint32_t count = 0, hits = 0, state = 0;
    static constexpr uint32_t mark = uint32_t(1)<<31;

    Check(const Map &grid, uint32_t l, uint32_t h, bool exc, bool alternate)
        : m(grid), lo(l), hi(h), exceptional(exc), flip(alternate),
          seen((3*grid.n+63)/64) {}

    // With parity fixed, every incidence is an opening or a closing.
    // Remember which openings occurred inside the exceptional interval.
    void link(uint32_t x, uint32_t y, uint32_t page, bool open) {
        auto &s = pending[page];
        uint32_t flag = state == 1 ? mark : 0;
        if (open) {
            s.push_back(y | flag);
        } else {
            require(!s.empty() && (s.back() & ~mark) == x, "direction or alternation");
            if (page == 1 && (s.back() & mark) != flag) {
                require(x < m.n, "crossing outside row A");
                ++hits;
            }
            s.pop_back();
        }
    }

    void horizontal(uint32_t x, uint32_t y, uint32_t r, uint32_t c, bool odd) {
        bool valley = m.east(r,c) ^ (flip && c+1 == m.cut);
        bool opening = odd == valley;
        if (exceptional && r == 2 && c == m.edge) {
            require(state == (opening ? 0u : 1u), "wrong exceptional direction");
            ++state;
        } else {
            link(x, y, c%2, opening);
        }
    }

    void visit(uint32_t r, uint32_t c) {
        require(c >= lo && c < hi && r < 3, "cell outside submap");
        uint32_t x = r*m.n+c;
        auto &u = seen[x/64];
        uint64_t mask = uint64_t(1) << (x%64);
        require(!(u & mask), "repeated cell");
        u |= mask;
        ++count;
        bool odd = (r+c)%2;
        if (c > lo) horizontal(x, x-1, r, c-1, odd);
        if (c+1 < hi) horizontal(x, x+1, r, c, odd);
        if (r > 0) link(x, x-m.n, 1+r, odd == m.south(r-1,c));
        if (r < 2) link(x, x+m.n, 2+r, odd == m.south(r,c));
    }

    void run(const std::vector<Block> &order, const char *name) {
        for (const auto &b : order) {
            if (!b.dir) {
                for (auto x : b.cells) visit(x.row, x.col);
                continue;
            }
            for (uint32_t j=0; j<m.d; ++j) {
                uint32_t a = b.dir==1 ? j : m.d-1-j;
                uint32_t start = m.first + a*m.width;
                for (auto x : b.cells) visit(x.row, start+(a%2 ? m.width-1-x.col : x.col));
            }
        }
        require(count == 3*(hi-lo), "incomplete order");
        for (const auto &s : pending) require(s.empty(), "unmatched edge");
        if (exceptional) require(state == 2 && hits == 2ull*m.passes, "exception count");
        std::cout << name << " cells " << count << " crossing pairs " << hits << std::endl;
    }
};

static std::vector<Block> overlap(const std::vector<Block> &order) {
    std::vector<Block> result;
    for (const auto &b : order) if (b.dir) result.push_back(b);
    return result;
}

int main() try {
    Map m;
    std::cout << "width " << m.n << " overlap " << m.stop-m.first << " exponent "
              << m.power << std::endl;
    Check(m,0,m.n,true,false).run(m.read_order(),"one hinge");
    Check(m,0,m.n,false,true).run(m.read_order(),"three changes");
    auto left = m.read_order();
    auto right = m.read_order();
    std::string extra;
    require(!(std::cin >> extra), "trailing data");
    // Equality of the expansion instructions gives exact equality of
    // the induced permutations, without a hash or a stored full list.
    require(overlap(left) == overlap(right), "different overlap orders");
    Check(m,0,m.stop,false,false).run(left,"prefix");
    Check(m,m.first,m.n,false,false).run(right,"suffix");
    std::cout << "All expanded orders verified." << std::endl;
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
