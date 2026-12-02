// List all records with a seven-edge facet cover, using an integer capacity
// bound at each branch. Print the number of distinct feasible seven-edge sets in every successful record.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Triple = array<int, 3>;
struct Option {
    Triple edge{};
    int n = 0;
};
struct Instance {
    vector<vector<Option>> rows;
    int count = 0;
    vector<char> chosen;
    set<vector<int>> solutions;
    Instance(const vector<Triple> &r) {
        int n = r.size(), size = 0;
        vector<Triple> facets(n, {-1, -1, -1});
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < 3; ++j)
                if (facets[i][j] < 0) {
                    int v = i, k = j;
                    do {
                        if (facets[v][k] >= 0)
                            throw runtime_error("bad face");
                        facets[v][k] = size;
                        int next = r[v][k];
                        auto it = find(r[next].begin(), r[next].end(), v);
                        if (it == r[next].end())
                            throw runtime_error("missing reverse dart");
                        k = (it - r[next].begin() + 1) % 3;
                        v = next;
                    } while (v != i || k != j);
                    ++size;
                }
        if (size != n / 2 + 2)
            throw runtime_error("non-spherical map");
        vector<vector<int>> ids(size, vector<int>(size, -1));
        for (auto f : facets)
            for (int a : f)
                for (int b : f)
                    ids[a][b] = 0;
        for (int a = 0; a < size; ++a)
            for (int b = a + 1; b < size; ++b)
                if (ids[a][b] < 0)
                    ids[a][b] = ids[b][a] = ++count;
        for (auto f : facets) {
            vector<Option> row;
            for (int x = 0; x < size; ++x)
                if (find(f.begin(), f.end(), x) == f.end()) {
                    Option opt;
                    for (int v : f)
                        if (ids[v][x])
                            opt.edge[opt.n++] = ids[v][x];
                    if (!opt.n) {
                        row.clear();
                        break;
                    }
                    row.push_back(opt);
                }
            if (!row.empty())
                rows.push_back(row);
        }
        chosen.resize(count + 1);
    }

    void search(int room) {
        array<int, 400> score{};
        const vector<Option> *branch = nullptr;
        int uncovered = 0, best = 100;
        for (auto &row : rows) {
            bool done = false;
            for (auto &opt : row) {
                bool complete = true;
                for (int j = 0; j < opt.n; ++j)
                    if (!chosen[opt.edge[j]]) {
                        complete = false;
                        break;
                    }
                if (complete) {
                    done = true;
                    break;
                }
            }
            if (done)
                continue;
            ++uncovered;
            int choices = 0;
            for (auto &opt : row) {
                Option add;
                for (int j = 0; j < opt.n; ++j)
                    if (!chosen[opt.edge[j]])
                        add.edge[add.n++] = opt.edge[j];
                if (add.n > room)
                    continue;
                ++choices;
                for (int j = 0; j < add.n; ++j)
                    score[add.edge[j]] += 6 / add.n;
            }
            if (!choices)
                return;
            if (choices < best) {
                best = choices;
                branch = &row;
            }
        }
        if (!uncovered) {
            if (room)
                throw runtime_error("cover below seven");
            vector<int> v;
            for (int i = 1; i <= count; ++i)
                if (chosen[i])
                    v.push_back(i);
            solutions.insert(v);
            return;
        }
        auto start = score.begin() + 1;
        nth_element(start, start + room, start + count, greater<int>());
        int top = 0;
        for (int i = 0; i < room; ++i)
            top += start[i];
        if (top < 6 * uncovered)
            return;
        for (auto &opt : *branch) {
            Option add;
            for (int j = 0; j < opt.n; ++j)
                if (!chosen[opt.edge[j]])
                    add.edge[add.n++] = opt.edge[j];
            if (add.n > room)
                continue;
            for (int j = 0; j < add.n; ++j)
                chosen[add.edge[j]] = 1;
            search(room - add.n);
            for (int j = 0; j < add.n; ++j)
                chosen[add.edge[j]] = 0;
        }
        return;
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        throw runtime_error("usage: order50-unique INPUT.pc");
    ifstream in(argv[1], ios::binary);
    string h(15, ' ');
    in.read(h.data(), 15);
    if (h != ">>planar_code<<")
        throw runtime_error("bad header");
    int n, index = 0;
    while ((n = in.get()) != EOF) {
        if (n < 38 || n > 48)
            throw runtime_error("unsupported order");
        vector<Triple> r(n);
        for (auto &row : r) {
            for (auto &v : row) {
                v = in.get() - 1;
                if (v < 0 || v >= n)
                    throw runtime_error("bad neighbor");
            }
            if (in.get() != 0)
                throw runtime_error("bad terminator");
        }
        ++index;
        Instance instance(r);
        instance.search(7);
        if (!instance.solutions.empty())
            cout << index << " " << instance.solutions.size() << "\n";
    }
}
