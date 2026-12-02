// Enumerate triangle-free catalogue entries in which an edge belongs to no
// Hamiltonian cycle. Output one-based record indices only.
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
    vector<Mask> neighbors, seen;
    vector<int> path;
    int unseen; // directed edge incidences
    explicit CycleSearch(int n) : order(n), neighbors(n), seen(n), path{0}, unseen(3 * n) {}

    void run(int last, Mask left) {
        if (!unseen)
            return;
        if (!left) {
            if ((neighbors[last] & 1) && path[1] < last) {
                for (int i = 0; i < order; ++i) {
                    int a = path[i], b = path[(i + 1) % order];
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
    if (argc != 2)
        throw runtime_error("usage: four-contacts CATALOGUE.pc");
    ifstream input(argv[1], ios::binary);
    string header(15, ' ');
    input.read(header.data(), 15);
    if (header != ">>planar_code<<")
        throw runtime_error("bad header");
    int n, records = 0;
    while ((n = input.get()) != EOF) {
        if (n < 4 || n > 34)
            throw runtime_error("unsupported order");
        CycleSearch graph(n);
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
        if (graph.unseen)
            cout << records << '\n';
    }
}
