// Compile with c++ -O3 -std=c++17 register_four_cutoff.cpp -o /tmp/register_four_cutoff
// Then run python3 register_four_distance.py --cutoff-data | /tmp/register_four_cutoff
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Hinge {
    int other;
    int page;
};

struct HalfOrder {
    int state;
    std::vector<int> cells;
};

struct Fixture {
    int width;
    int half;
    std::vector<std::vector<Hinge>> incident;
    std::vector<std::vector<int>> predecessors;
    std::vector<int> spacer_order;
    std::vector<HalfOrder> half_orders;
};

Fixture read_fixture() {
    Fixture fixture;
    int spacers, hinges, orders;
    if (!(std::cin >> fixture.width >> fixture.half >> spacers >> hinges >> orders)
        || fixture.width != 226 || fixture.half != 11 || spacers != 204
        || hinges != 5 * fixture.width - 3 || orders != 36) {
        throw std::runtime_error("expected cutoff data for the width-226 fixture");
    }
    int size = 3 * fixture.width;
    fixture.incident.resize(size);
    fixture.predecessors.resize(size);
    std::vector<int> pages(size);
    for (int i = 0; i < hinges; ++i) {
        int first, second, page, forward;
        if (!(std::cin >> first >> second >> page >> forward)
            || first < 0 || first >= second || second >= size
            || page < 0 || page > 3 || (forward != 0 && forward != 1)) {
            throw std::runtime_error("invalid hinge");
        }
        int row = first / fixture.width;
        int column = first % fixture.width;
        bool longitudinal = second == first + 1 && second / fixture.width == row
                            && page == column % 2;
        bool transverse = second == first + fixture.width && page == 2 + row;
        int page_bit = 1 << page;
        if ((!longitudinal && !transverse) || ((pages[first] | pages[second]) & page_bit))
            throw std::runtime_error("edge is missing from the natural grid or is repeated");
        pages[first] |= page_bit;
        pages[second] |= page_bit;
        fixture.incident[first].push_back({second, page});
        fixture.incident[second].push_back({first, page});
        if (forward)
            fixture.predecessors[second].push_back(first);
        else
            fixture.predecessors[first].push_back(second);
    }

    fixture.spacer_order.resize(3 * spacers);
    for (int &cell : fixture.spacer_order) {
        if (!(std::cin >> cell) || cell < 0 || cell >= size)
            throw std::runtime_error("invalid spacer order");
    }
    // Each consecutive pair must be ordered by a directed path of grid hinges.
    for (std::size_t i = 1; i < fixture.spacer_order.size(); ++i) {
        int target = fixture.spacer_order[i - 1];
        int later = fixture.spacer_order[i];
        std::vector<bool> seen(size);
        std::vector<int> search{later};
        seen[later] = true;
        while (!search.empty() && !seen[target]) {
            int cell = search.back();
            search.pop_back();
            for (int parent : fixture.predecessors[cell]) {
                if (!seen[parent]) {
                    seen[parent] = true;
                    search.push_back(parent);
                }
            }
        }
        if (target == later || !seen[target])
            throw std::runtime_error("spacer order is not forced by the directed grid");
    }
    for (int i = 0; i < orders; ++i) {
        HalfOrder entry;
        if (!(std::cin >> entry.state) || entry.state < 0 || entry.state > 15)
            throw std::runtime_error("invalid feature state");
        entry.cells.resize(3 * fixture.half);
        for (int &cell : entry.cells) {
            if (!(std::cin >> cell) || cell < 0 || cell >= 3 * fixture.half)
                throw std::runtime_error("invalid half order");
        }
        fixture.half_orders.push_back(std::move(entry));
    }
    return fixture;
}

class JoinSearch {
public:
    explicit JoinSearch(const Fixture &fixture)
        : fixture(fixture), size(3 * fixture.width), owner(size), position(size), needed(size) {}

    bool feasible(const HalfOrder &left, const HalfOrder &right) {
        chains[0].clear();
        chains[1].clear();
        chains[2] = fixture.spacer_order;
        for (int cell : left.cells)
            chains[0].push_back(cell / fixture.half * fixture.width + cell % fixture.half);
        for (int cell : right.cells)
            chains[1].push_back(cell / fixture.half * fixture.width
                                + fixture.width - 1 - cell % fixture.half);

        std::fill(owner.begin(), owner.end(), -1);
        for (int chain = 0; chain < 3; ++chain) {
            lengths[chain] = chains[chain].size();
            for (int index = 0; index < lengths[chain]; ++index) {
                int cell = chains[chain][index];
                if (owner[cell] >= 0)
                    throw std::runtime_error("chains repeat a cell");
                owner[cell] = chain;
                position[cell] = index;
            }
        }
        if (std::find(owner.begin(), owner.end(), -1) != owner.end())
            throw std::runtime_error("chains omit a cell");
        if (!compute_demands())
            return false;

        used = {0, 0, 0};
        for (auto &page : pending)
            page.clear();
        for (auto &page : pending_positions)
            for (auto &chain : page)
                chain.clear();
        return visit(0);
    }

private:
    const Fixture &fixture;
    int size;
    std::array<std::vector<int>, 3> chains;
    std::array<int, 3> lengths;
    std::array<int, 3> used;
    std::vector<int> owner;
    std::vector<int> position;
    std::vector<std::array<int, 3>> needed;
    std::array<std::vector<int>, 4> pending;
    std::array<std::array<std::vector<int>, 3>, 4> pending_positions;

    bool compute_demands() {
        std::fill(needed.begin(), needed.end(), std::array<int, 3>{0, 0, 0});
        std::array<int, 3> prefix{0, 0, 0};
        for (int count = 0; count < size; ++count) {
            bool advanced = false;
            for (int chain = 0; chain < 3; ++chain) {
                int index = prefix[chain];
                if (index == lengths[chain])
                    continue;
                int cell = chains[chain][index];
                const auto &parents = fixture.predecessors[cell];
                if (std::any_of(parents.begin(), parents.end(), [&](int parent) {
                    return position[parent] >= prefix[owner[parent]];
                }))
                    continue;

                auto include = [&](int parent) {
                    for (int side = 0; side < 3; ++side)
                        needed[cell][side] = std::max(needed[cell][side], needed[parent][side]);
                    int parent_chain = owner[parent];
                    needed[cell][parent_chain] =
                        std::max(needed[cell][parent_chain], position[parent] + 1);
                };
                if (index > 0)
                    include(chains[chain][index - 1]);
                for (int parent : parents)
                    include(parent);
                ++prefix[chain];
                advanced = true;
                break;
            }
            if (!advanced)
                return false;
        }
        return true;
    }

    bool available(int cell) const {
        for (int chain = 0; chain < 3; ++chain)
            if (needed[cell][chain] > used[chain])
                return false;
        return true;
    }

    bool placed(int cell) const {
        return position[cell] < used[owner[cell]];
    }

    bool respects_stack(int cell) const {
        for (auto [other, page] : fixture.incident[cell]) {
            if (placed(other)) {
                if (pending[page].empty() || pending[page].back() != cell)
                    return false;
            } else {
                // The new closer must occur before each older closer.
                for (int chain = 0; chain < 3; ++chain) {
                    const auto &older = pending_positions[page][chain];
                    if (!older.empty() && needed[other][chain] > older.back())
                        return false;
                }
            }
        }
        return true;
    }

    void push(int page, int closer) {
        pending[page].push_back(closer);
        pending_positions[page][owner[closer]].push_back(position[closer]);
    }

    void pop(int page, int closer) {
        pending[page].pop_back();
        pending_positions[page][owner[closer]].pop_back();
    }

    bool visit(int count) {
        if (count == size)
            return true;
        for (int chain = 0; chain < 3; ++chain) {
            if (used[chain] == lengths[chain])
                continue;
            int cell = chains[chain][used[chain]];
            if (!available(cell) || !respects_stack(cell))
                continue;

            for (auto [other, page] : fixture.incident[cell]) {
                if (placed(other))
                    pop(page, cell);
                else
                    push(page, other);
            }
            ++used[chain];
            if (visit(count + 1))
                return true;
            --used[chain];

            for (auto [other, page] : fixture.incident[cell]) {
                if (placed(other))
                    push(page, cell);
                else
                    pop(page, other);
            }
        }
        return false;
    }
};

int main(int argc, char **argv) {
    if (argc != 1) {
        if (argc == 2 && std::string(argv[1]) == "--help") {
            std::cout << "Read cutoff data from register_four_distance.py --cutoff-data on stdin.\n";
            return 0;
        }
        std::cerr << "Usage: register_four_cutoff < cutoff-data\n";
        return 2;
    }

    try {
        Fixture fixture = read_fixture();
        JoinSearch search(fixture);
        int tested = 0;
        for (const auto &left : fixture.half_orders) {
            for (const auto &right : fixture.half_orders) {
                if (left.state == right.state)
                    continue;
                if (search.feasible(left, right))
                    throw std::runtime_error("found a fold with mismatched feature states");
                ++tested;
            }
        }
        if (tested != 1204)
            throw std::runtime_error("unexpected count of mismatched half-order pairs");
        std::cout << "t=204: all " << tested << " mismatched half-order pairs rejected\n";
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
