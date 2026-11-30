// Eliminate sparse affine GF(4) equations; verify any separator against the input.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <queue>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using Word = std::uint32_t;
using Row = std::vector<Word>;
constexpr unsigned product[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};

Word read_word(std::istream& in) {
    unsigned char b[4];
    if (!in.read(reinterpret_cast<char*>(b), 4))
        throw std::runtime_error("truncated input");
    return Word(b[0]) | (Word(b[1]) << 8) | (Word(b[2]) << 16) | (Word(b[3]) << 24);
}

void write_word(std::ostream& out, Word word) {
    const unsigned char b[] = {
        static_cast<unsigned char>(word), static_cast<unsigned char>(word >> 8),
        static_cast<unsigned char>(word >> 16), static_cast<unsigned char>(word >> 24)
    };
    out.write(reinterpret_cast<const char*>(b), 4);
}

std::vector<Row> read_rows(const std::string& path, unsigned limit, Word& columns) {
    std::ifstream in(path, std::ios::binary);
    char header[8];
    if (!in.read(header, 8) || std::string(header, 8) != "F4ROWS01")
        throw std::runtime_error("invalid header");
    columns = read_word(in);
    if (columns != 314726)
        throw std::runtime_error("invalid column count");
    std::vector<Row> rows;
    while (rows.size() <= limit && in.peek() != std::ifstream::traits_type::eof()) {
        const Word size = read_word(in);
        if (size > columns)
            throw std::runtime_error("invalid row size");
        Row row;
        row.reserve(size);
        Word previous = columns;
        for (Word j = 0; j < size; ++j) {
            const Word x = read_word(in);
            if ((x >> 2) >= previous || !(x & 3))
                throw std::runtime_error("invalid row order or coefficient");
            previous = x >> 2;
            row.push_back(x);
        }
        rows.push_back(std::move(row));
    }
    if (rows.size() != std::size_t(limit) + 1)
        throw std::runtime_error("missing target or sample rows");
    return rows;
}

struct Pivot {
    Word column, row, coefficient;
};

unsigned dot(const Row& row, const std::vector<unsigned char>& x) {
    unsigned answer = 0;
    for (auto a : row)
        answer ^= product[a & 3][x[a >> 2]];
    return answer;
}

int main(int argc, char** argv) try {
    if (argc < 4 || argc > 6)
        throw std::runtime_error("usage: peel FILE ROWS SECONDS [SEPARATOR [RESIDUAL]]");
    const unsigned limit = std::stoul(argv[2]), seconds = std::stoul(argv[3]);
    Word columns = 0;
    auto rows = read_rows(argv[1], limit, columns);
    const Row affine = rows.front();
    if (affine.empty()) {
        std::cout << "target in sampled span\n";
        return 0;
    }
    std::vector<unsigned char> rhs(rows.size());
    rhs[0] = 1;
    std::vector<std::unordered_set<Word>> linked(columns);
    constexpr unsigned MaxSupport = 262144;
    constexpr std::size_t MaxCoefficients = 18000000;
    constexpr std::size_t MaxQueue = 1500000;
    std::size_t active = 0, largest = 0, total = 0;
    std::vector<Word> leaves;
    using Choice = std::pair<unsigned, Word>;
    std::priority_queue<Choice, std::vector<Choice>, std::greater<Choice>> ready;
    auto initialize_queue = [&]() {
        ready = decltype(ready)();
        for (Word i = 0; i < rows.size(); ++i)
            if (!rows[i].empty())
                ready.emplace(rows[i].size(), i);
    };
    std::vector<bool> removed(rows.size());
    for (Word i = 0; i < rows.size(); ++i) {
        if (rows[i].empty())
            continue;
        ++active;
        total += rows[i].size();
        largest = std::max(largest, rows[i].size());
        for (Word x : rows[i])
            linked[x >> 2].insert(i);
    }
    for (Word j = 0; j < columns; ++j)
        if (linked[j].size() == 1)
            leaves.push_back(j);
    initialize_queue();
    const auto start = std::chrono::steady_clock::now();
    std::vector<Pivot> pivots;
    bool inconsistent = false;
    const char* stop = "queue exhausted";
    while (!ready.empty()) {
        if (total >= MaxCoefficients) {
            stop = "coefficient limit";
            break;
        }
        if (std::chrono::steady_clock::now() - start >= std::chrono::seconds(seconds)) {
            stop = "time limit";
            break;
        }
        if (ready.size() > MaxQueue) {
            ready = decltype(ready)();
            for (Word i = 0; i < rows.size(); ++i)
                if (!removed[i] && !rows[i].empty())
                    ready.emplace(rows[i].size(), i);
        }
        Word row = 0;
        Word pivot = 0;
        unsigned degree = 0;
        while (!leaves.empty()) {
            const Word j = leaves.back();
            leaves.pop_back();
            if (linked[j].size() == 1) {
                row = *linked[j].begin();
                pivot = *std::lower_bound(rows[row].begin(), rows[row].end(), j << 2,
                    [](Word x, Word y) { return (x >> 2) > (y >> 2); });
                degree = 1;
                break;
            }
        }
        if (!degree) {
            std::array<Choice, 32> candidates;
            unsigned count = 0;
            auto cost = std::numeric_limits<std::size_t>::max();
            while (count < candidates.size() && !ready.empty()) {
                auto [size, i] = ready.top();
                ready.pop();
                if (removed[i] || rows[i].size() != size)
                    continue;
                candidates[count++] = {size, i};
                for (Word x : rows[i]) {
                    const unsigned d = linked[x >> 2].size();
                    const std::size_t fill = std::size_t(size - 1) * (d - 1);
                    if (fill < cost) {
                        cost = fill;
                        row = i;
                        pivot = x;
                        degree = d;
                    }
                }
                if (cost <= size - 1)
                    break;
            }
            for (unsigned i = 0; i < count; ++i)
                if (candidates[i].second != row)
                    ready.push(candidates[i]);
            if (!degree)
                continue;
        }
        const auto size = rows[row].size();
        if (size > MaxSupport || total + size * (degree - 1) > MaxCoefficients) {
            stop = "coefficient or support limit";
            break;
        }
        const Word col = pivot >> 2;
        const Word inv = product[pivot & 3][pivot & 3];
        auto& source = rows[row];
        removed[row] = true;
        --active;
        pivots.push_back({col, row, pivot & 3});
        auto remove_link = [&](Word j, Word i) {
            linked[j].erase(i);
            if (linked[j].size() == 1)
                leaves.push_back(j);
        };
        for (Word x : source)
            remove_link(x >> 2, row);
        while (!linked[col].empty()) {
            const Word i = *linked[col].begin();
            auto& dest = rows[i];
            const auto at = std::lower_bound(dest.begin(), dest.end(), col << 2,
                [](Word x, Word y) { return (x >> 2) > (y >> 2); });
            const unsigned scale = product[inv][*at & 3];
            rhs[i] ^= product[scale][rhs[row]];
            Row next;
            next.reserve(dest.size() + source.size());
            std::size_t a = 0, b = 0;
            while (a < dest.size() || b < source.size()) {
                if (b == source.size() ||
                    (a < dest.size() && (dest[a] >> 2) > (source[b] >> 2))) {
                    next.push_back(dest[a++]);
                } else if (a == dest.size() || (dest[a] >> 2) < (source[b] >> 2)) {
                    const Word x = source[b++];
                    next.push_back((x & ~3u) | product[scale][x & 3]);
                    linked[x >> 2].insert(i);
                } else {
                    const Word x = dest[a++], y = source[b++];
                    const Word z = (x & 3) ^ product[scale][y & 3];
                    if (z)
                        next.push_back((x & ~3u) | z);
                    else
                        remove_link(x >> 2, i);
                }
            }
            total += next.size();
            total -= dest.size();
            largest = std::max(largest, next.size());
            dest = Row(next.begin(), next.end());
            if (dest.empty()) {
                --active;
                if (rhs[i])
                    inconsistent = true;
            } else {
                ready.emplace(dest.size(), i);
            }
        }
        if (pivots.size() % 10000 == 0)
            std::cerr << "pivots " << pivots.size() << " active " << active
                      << " coefficients " << total << " pivot width " << size
                      << " degree " << degree << '\n';
        if (inconsistent)
            break;
    }
    std::cout << "sample rows " << limit << " plus one affine constraint\n"
              << "pivots " << pivots.size() << " active " << active
              << " stored coefficients " << total << " largest row " << largest << '\n';
    if (inconsistent) {
        std::cout << "target in sampled span\n";
    } else if (active) {
        const auto used = std::count_if(linked.begin(), linked.end(),
            [](const auto& links) { return !links.empty(); });
        std::cout << "unresolved equations on " << used << " active columns; stop " << stop
                  << "\naffine equation left unchanged "
                  << (!removed[0] && rhs[0] == 1 && rows[0] == affine) << '\n';
        if (argc == 6) {
            std::ofstream out(argv[5], std::ios::binary);
            out.write("F4AFFN01", 8);
            write_word(out, columns);
            write_word(out, active);
            std::size_t remaining = 0;
            unsigned nonzero_rhs = 0;
            for (Word i = 0; i < rows.size(); ++i) {
                if (removed[i] || rows[i].empty())
                    continue;
                remaining += rows[i].size();
                nonzero_rhs += rhs[i] != 0;
                write_word(out, rows[i].size());
                write_word(out, rhs[i]);
                for (auto term : rows[i])
                    write_word(out, term);
            }
            if (!out)
                throw std::runtime_error("writing residual failed");
            std::cout << "residual coefficients " << remaining
                      << " nonzero right hand sides " << nonzero_rhs << '\n';
        }
    } else {
        std::vector<unsigned char> x(columns);
        for (auto it = pivots.rbegin(); it != pivots.rend(); ++it)
            x[it->column] = product[product[it->coefficient][it->coefficient]]
                [rhs[it->row] ^ dot(rows[it->row], x)];
        const auto input = read_rows(argv[1], limit, columns);
        for (Word i = 0; i < input.size(); ++i)
            if (dot(input[i], x) != (i == 0))
                throw std::runtime_error("separator does not satisfy input");
        unsigned weight = 0;
        for (auto a : x)
            weight += a != 0;
        std::cout << "target outside sampled span; verified separator support " << weight << '\n';
        if (argc >= 5) {
            std::ofstream out(argv[4]);
            for (Word i = 0; i < x.size(); ++i)
                if (x[i])
                    out << i << ' ' << unsigned(x[i]) << '\n';
            if (!out)
                throw std::runtime_error("writing separator failed");
        }
    }
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
