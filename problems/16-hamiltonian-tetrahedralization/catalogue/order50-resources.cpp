// Necessary clique covers after projecting all exterior vertices to each cap
// vertex in turn. Real edges cost two units, crossing-endpoint tokens cost one.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Triple = array<int, 3>;
struct Option {
    array<unsigned char, 3> id{};
    unsigned char count = 0;
};

struct Core {
    vector<Triple> faces;
    vector<vector<int>> edge;
    int size = 0, missing = 0;
    Core(const vector<Triple> &rotation) : faces(rotation.size(), {-1, -1, -1}) {
        for (int root = 0; root < (int)rotation.size(); ++root)
            for (int port = 0; port < 3; ++port) {
                if (faces[root][port] >= 0)
                    continue;
                int v = root, k = port;
                do {
                    if (faces[v][k] >= 0)
                        throw runtime_error("bad face walk");
                    faces[v][k] = size;
                    int w = rotation[v][k];
                    const auto &r = rotation[w];
                    auto at = find(r.begin(), r.end(), v);
                    if (at == r.end())
                        throw runtime_error("nonreciprocal");
                    k = (at - r.begin() + 1) % 3;
                    v = w;
                } while (v != root || k != port);
                ++size;
            }
        if (size != (int)rotation.size() / 2 + 2)
            throw runtime_error("incorrect dual order");
        edge.assign(size, vector<int>(size, -1));
        for (auto f : faces)
            for (int a : f)
                for (int b : f)
                    edge[a][b] = 0;
        for (int a = 0; a < size; ++a)
            for (int b = a + 1; b < size; ++b)
                if (edge[a][b] < 0)
                    edge[a][b] = edge[b][a] = ++missing;
        if (missing + size >= 256)
            throw runtime_error("resource labels too large");
    }
};

struct Test {
    const Core &core;
    vector<vector<Option>> rows;
    array<bool, 256> chosen{};
    Test(const Core &graph, int cap) : core(graph) {
        auto C = graph.faces.at(cap);
        for (int c : C)
            for (auto f : graph.faces) {
                vector<Option> row;
                for (int apex = 0; apex < graph.size; ++apex) {
                    if (find(f.begin(), f.end(), apex) != f.end())
                        continue;
                    array<Option, 8> choices{};
                    int count = 1;
                    for (int v : f) {
                        int real = graph.edge[v][apex];
                        if (!real)
                            continue;
                        bool optional = (v == c || apex == c);
                        if (optional) {
                            int endpoint = v == c ? apex : v;
                            for (int j = 0; j < count; ++j) {
                                choices[j + count] = choices[j];
                                auto &u = choices[j + count];
                                u.id[u.count++] = graph.missing + 1 + endpoint;
                            }
                        }
                        for (int j = 0; j < count; ++j) {
                            auto &u = choices[j];
                            u.id[u.count++] = real;
                        }
                        if (optional)
                            count *= 2;
                    }
                    if (!choices[0].count) {
                        row.clear();
                        break;
                    }
                    row.insert(row.end(), choices.begin(), choices.begin() + count);
                }
                if (!row.empty())
                    rows.push_back(std::move(row));
            }
    }
    bool visit(int realLeft, int tokensLeft) {
        const vector<Option> *best = nullptr;
        int minMoves = 10000;
        for (auto &row : rows) {
            int moves = 0;
            bool done = false;
            for (const auto &option : row) {
                int real = 0, tokens = 0;
                for (int j = 0; j < option.count; ++j) {
                    int e = option.id[j];
                    if (!chosen[e])
                        (e <= core.missing ? real : tokens)++;
                }
                if (!real && !tokens) {
                    done = true;
                    break;
                }
                if (real <= realLeft && tokens <= tokensLeft)
                    ++moves;
            }
            if (done)
                continue;
            if (!moves)
                return false;
            if (moves < minMoves) {
                minMoves = moves;
                best = &row;
            }
        }
        if (!best)
            return true;
        for (const auto &option : *best) {
            int real = 0, tokens = 0;
            Option add;
            for (int j = 0; j < option.count; ++j) {
                int e = option.id[j];
                if (!chosen[e]) {
                    (e <= core.missing ? real : tokens)++;
                    add.id[add.count++] = e;
                }
            }
            if (real > realLeft || tokens > tokensLeft)
                continue;
            for (int j = 0; j < add.count; ++j)
                chosen[add.id[j]] = true;
            bool found = visit(realLeft - real, tokensLeft - tokens);
            for (int j = 0; j < add.count; ++j)
                chosen[add.id[j]] = false;
            if (found)
                return true;
        }
        return false;
    }
};
int main(int argc, char **argv) {
    if (argc != 4)
        throw runtime_error("usage: order50-resources CATALOGUE.pc CAPS.txt a|b");
    if (string(argv[3]) != "a" && string(argv[3]) != "b")
        throw runtime_error("unknown cap condition");
    bool a = string(argv[3]) == "a";
    int limit = a ? 6 : 7;
    ifstream caps(argv[2]);
    if (!caps)
        throw runtime_error("cannot read marked cap list");
    int record, cap;
    bool active = bool(caps >> record >> cap);
    ifstream input(argv[1], ios::binary);
    string h(15, ' ');
    input.read(h.data(), 15);
    if (h != ">>planar_code<<")
        throw runtime_error("bad header");
    int n, index = 0, marked = 0, failures = 0;
    while ((n = input.get()) != EOF) {
        ++index;
        if (n < 4 || n > 36)
            throw runtime_error("unexpected order");
        if (!active || index < record) {
            input.seekg(4 * n, ios::cur);
            continue;
        }
        if (index != record)
            throw runtime_error("unsorted caps");
        vector<Triple> r(n);
        for (auto &row : r) {
            for (auto &v : row) {
                v = input.get() - 1;
                if (v < 0 || v >= n)
                    throw runtime_error("invalid vertex");
            }
            if (input.get() != 0)
                throw runtime_error("bad row");
        }
        Core graph(r);
        while (active && record == index) {
            ++marked;
            Test test(graph, cap);
            for (int real = 0; 2 * real < limit; ++real) {
                int tokens = limit - 2 * real;
                if (test.visit(real, tokens)) {
                    ++failures;
                    cout << record << " " << cap << " " << real << " " << tokens << "\n";
                }
            }
            active = bool(caps >> record >> cap);
        }
    }
    if (active)
        throw runtime_error("unread cap");
    cerr << "records " << index << " caps " << marked << " failures " << failures << "\n";
}
