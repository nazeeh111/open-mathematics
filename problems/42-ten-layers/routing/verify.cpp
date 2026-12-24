// Standalone coverage verifier. No square ordering or optimizer is used.
// A record is a little-endian test, or 65535 for a fully checked solution cell.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
constexpr int D = 6, M = 13;
using Edge = std::pair<int,int>;
using Choice = std::tuple<int,int,int>;
void check(bool b) {
    if (!b) throw std::runtime_error("invalid case or certificate");
}
long long nodes = 0, closed = 0, solutions = 0;
bool on(int x, int i) { return (x >> i) & 1; }
bool exchanges(int x, int i, int j) { return on(x,i) && !on(x,j); }
bool sorted(int x, int width) {
    for (int i = 1; i < width; ++i) if (exchanges(x,i-1,i)) return false;
    return true;
}

struct Verifier {
    int index, n, l, h;
    int mask[5]{};
    std::vector<Edge> forced[D];
    bool occupied[D][M]{}, forbidden[D][M][M]{};

    void add(int t, int i, int j) {
        check(0 <= i && i < j && j < n && !occupied[t][i] && !occupied[t][j]);
        check(!forbidden[t][i][j]);
        occupied[t][i] = occupied[t][j] = true;
        forced[t].emplace_back(i,j);
    }
    int run(int t, int x) const {
        for (auto [i,j] : forced[t]) if (exchanges(x,i,j)) x ^= (1 << i) | (1 << j);
        return x;
    }
    void read_case(const std::string& code, std::istream& in) {
        check(bool(in >> l >> h));
        check(l >= 0 && l <= 5 && h >= 0 && h <= 5);
        check(l+h <= 2 || (l == 5 && !h) || (h == 5 && !l));
        n = 8+l+h;
        for (int i = 0; i < l+h; ++i)
            check(bool(in >> mask[i]) && 0 < mask[i] && mask[i] < 256);
        int rows = (n == 8 ? 2 : D);
        check(int(code.size()) == 8*rows);
        for (int t = 0; t < rows; ++t) {
            for (int i = 0; i < 8; ++i) {
                int j = code[8*t+i]-'0';
                check(0 <= j && j < 8 && code[t*8+j] == '0'+i);
                if (i < j) add(t,i+l,j+l);
            }
            if (n == 8) for (int i = 0; i < 8; ++i) occupied[t][i] = true;
        }
        if (n != 8) {
            // An extra comparison between free central positions may
            // never move bits in a trial with all exterior inputs fixed.
            for (int y = 0; y < 256; ++y) {
                int x = (y << l) + (((1 << h)-1) << (8+l));
                for (int t = 0; t < D; ++t) {
                    for (int i = l; i < l+8; ++i) if (!occupied[t][i])
                        for (int j = i+1; j < l+8; ++j) if (!occupied[t][j])
                            if (exchanges(x,i,j)) forbidden[t][i][j] = true;
                    x = run(t,x);
                }
                check(sorted(x,n));
            }
        }
    }
    bool member(int x) const {
        if (x >= (1 << n)) return false;
        for (int i = 0; i < l+h; ++i) {
            int position = i < l ? l-1-i : 8+i;
            for (int j = 0; j < 8; ++j) if (on(mask[i],j)) {
                if (i < l && exchanges(x,position,l+j)) return false;
                if (i >= l && exchanges(x,l+j,position)) return false;
            }
        }
        if (l == 5 && exchanges(x,0,4)) return false;
        if (h == 5 && exchanges(x,8,12)) return false;
        return true;
    }
    bool open(int t, int i, int j) const {
        return !occupied[t][i] && !occupied[t][j] && !forbidden[t][i][j];
    }
    void positive() const {
        check(n <= 10);
        bool seen[D][M]{};
        for (int y = 0; y < (1 << n); ++y) if (member(y)) {
            int x = y;
            for (int t = 0; t < D; ++t) {
                // No further active comparison is left undecided.
                for (int i = 0; i < n; ++i) if (on(x,i) && !occupied[t][i])
                    for (int j = i+1; j < n; ++j)
                        if (!on(x,j)) check(!open(t,i,j));
                for (auto [i,j] : forced[t]) if (exchanges(x,i,j)) seen[t][i] = true;
                x = run(t,x);
            }
            check(sorted(x,n));
        }
        std::cout << index << ' ';
        for (int t = 0; t < D; ++t) {
            auto row = std::string("0123456789").substr(0,n);
            for (auto [i,j] : forced[t]) {
                check(seen[t][i]);
                std::swap(row[i],row[j]);
            }
            std::cout << row;
        }
        std::cout << '\n';
        ++solutions;
    }
    void visit() {
        int lo = std::cin.get(), hi = std::cin.get();
        check(lo >= 0 && hi >= 0);
        int x = lo+256*hi;
        ++nodes;
        if (x == 65535) {
            positive();
            return;
        }
        check(member(x));
        // Every completion either has a first optional exchange along
        // this trajectory or leaves this entire trajectory unchanged.
        std::vector<Choice> choices;
        for (int t = 0; t < D; ++t) {
            for (int i = 0; i < n; ++i) if (!occupied[t][i] && on(x,i))
                for (int j = i+1; j < n; ++j)
                    if (!on(x,j) && open(t,i,j)) choices.emplace_back(t,i,j);
            x = run(t,x);
        }
        bool already = sorted(x,n);
        if (choices.empty()) {
            check(!already);
            ++closed;
            return;
        }
        for (auto [t,i,j] : choices) {
            add(t,i,j);
            visit();
            forced[t].pop_back();
            occupied[t][i] = occupied[t][j] = false;
            forbidden[t][i][j] = true;
        }
        if (already) visit();
        for (auto [t,i,j] : choices) forbidden[t][i][j] = false;
    }
};
}

int main(int argc, char** argv) try {
    check(argc == 2);
    std::ifstream in(argv[1]);
    check(bool(in));
    int count = 0;
    std::string code;
    while (in >> code) {
        Verifier v;
        v.index = count++;
        v.read_case(code,in);
        v.visit();
    }
    check(count && in.eof() && std::cin.peek() == EOF && std::cin.eof() && std::cout.good());
    std::cerr << count << ' ' << nodes << ' ' << closed << ' ' << solutions << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
