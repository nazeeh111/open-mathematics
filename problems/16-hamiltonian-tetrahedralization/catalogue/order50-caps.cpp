// Output one-based catalogue records and zero-based nodes with an incident
// compulsory edge (a) or forbidden edge (b).
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;

struct CycleSearch {
    int order;
    vector<Mask> neighbors, seen, omitted;
    bool compulsory;
    vector<int> path;
    int unseen; // directed edge incidences
    CycleSearch(int n, bool testCompulsory)
        : order(n), neighbors(n), seen(n), omitted(n), compulsory(testCompulsory), path{0},
          unseen(3 * n) {}

    void run(int last, Mask left) {
        if (!compulsory && !unseen)
            return;
        if (!left) {
            if ((neighbors[last] & 1) && path[1] < last) {
                for (int i = 0; i < order; ++i) {
                    int a = path[i], b = path[(i + 1) % order];
                    int previous = path[(i + order - 1) % order];
                    omitted[a] |= neighbors[a] & ~((Mask(1) << previous) | (Mask(1) << b));
                    if (!(seen[a] & (Mask(1) << b))) {
                        seen[a] |= Mask(1) << b;
                        seen[b] |= Mask(1) << a;
                        unseen -= 2;
                    }
                }
            }
            return;
        }
        Mask available = left | 1 | (Mask(1) << last);
        for (Mask r = left; r; r &= r - 1) {
            if (popcount(neighbors[countr_zero(r)] & available) < 2)
                return;
        }
        for (Mask choices = neighbors[last] & left; choices; choices &= choices - 1) {
            int v = countr_zero(choices);
            path.push_back(v);
            run(v, left ^ (Mask(1) << v));
            path.pop_back();
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 3)
        throw runtime_error("usage: order50-caps CATALOGUE.pc a|b");
    if (string(argv[2]) != "a" && string(argv[2]) != "b")
        throw runtime_error("unknown cap condition");
    ifstream input(argv[1], ios::binary);
    string header(15, ' ');
    input.read(header.data(), 15);
    if (header != ">>planar_code<<")
        throw runtime_error("bad header");
    int n, records = 0;
    while ((n = input.get()) != EOF) {
        if (n < 4 || n > 36)
            throw runtime_error("unsupported order");
        CycleSearch graph(n, string(argv[2]) == "a");
        for (auto &mask : graph.neighbors) {
            for (int j = 0; j < 3; ++j) {
                int v = input.get() - 1;
                if (v < 0 || v >= n)
                    throw runtime_error("invalid label");
                mask |= Mask(1) << v;
            }
            if (input.get() != 0 || popcount(mask) != 3)
                throw runtime_error("invalid row");
        }
        ++records;
        graph.run(0, ((Mask(1) << n) - 1) ^ 1);
        for (int i = 0; i < n; ++i) {
            bool selected = graph.compulsory ? graph.omitted[i] != graph.neighbors[i]
                                             : graph.seen[i] != graph.neighbors[i];
            if (selected)
                cout << records << " " << i << '\n';
        }
    }
}
