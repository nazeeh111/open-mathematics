// Certify exclusion using arbitrary integer facet weights. Exit 2 lists the
// inconclusive records; this is a lower bound, not a feasible-cover test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Triple = array<int, 3>;
struct Term {
    int edge, facet, gain;
};

// Shift a fixed six units per apex choice between its missing spokes.
// Every intermediate allocation is an integer certificate candidate.
bool balanced(vector<Term> terms, int facetCount, int edgeCount, int budget,
              ostream *certificate) {
    vector<int> capacity(edgeCount + 1);
    for (const auto &t : terms)
        capacity[t.edge] += t.gain;
    vector<int> boundaries{0};
    for (size_t j = 0; j < terms.size();) {
        j += 6 / terms[j].gain;
        boundaries.push_back(j);
    }
    for (int round = 0; round < 20; ++round) {
        bool changed = false;
        for (size_t group = 1; group < boundaries.size(); ++group) {
            int first = boundaries[group - 1], end = boundaries[group];
            for (int a = first; a < end; ++a)
                for (int b = first; b < end; ++b) {
                    auto &x = terms[a];
                    auto &y = terms[b];
                    int move = min(x.gain, (capacity[x.edge] - capacity[y.edge]) / 2);
                    if (move <= 0)
                        continue;
                    x.gain -= move;
                    y.gain += move;
                    capacity[x.edge] -= move;
                    capacity[y.edge] += move;
                    changed = true;
                }
        }
        auto sorted = capacity;
        partial_sort(sorted.begin(), sorted.begin() + budget, sorted.end(), greater<int>());
        int sum = 0;
        for (int j = 0; j < budget; ++j)
            sum += sorted[j];
        if (sum < 6 * facetCount) {
            if (certificate) {
                *certificate << "B ";
                for (auto t : terms)
                    *certificate << char('0' + t.gain);
                *certificate << '\n';
            }
            return true;
        }
        if (!changed)
            return false;
    }
    return false;
}

bool excluded(const vector<Triple> &rotation, int budget, ostream *certificate,
              bool bridgeless) {
    int sides = rotation.size(), size = 0;
    vector<Triple> facets(sides, {-1, -1, -1});
    for (int i = 0; i < sides; ++i)
        for (int j = 0; j < 3; ++j) {
            if (facets[i][j] >= 0)
                continue;
            int v = i, k = j;
            do {
                if (facets[v][k] >= 0)
                    throw runtime_error("face walk did not close");
                facets[v][k] = size;
                int next = rotation[v][k];
                auto &r = rotation.at(next);
                auto back = find(r.begin(), r.end(), v);
                if (back == r.end())
                    throw runtime_error("asymmetric rotation");
                k = (back - r.begin() + 1) % 3;
                v = next;
            } while (v != i || k != j);
            ++size;
        }
    if (size != sides / 2 + 2)
        throw runtime_error("non-spherical rotation");
    for (auto &f : facets)
        sort(f.begin(), f.end());
    vector<vector<int>> pair(size, vector<int>(size, -1));
    for (auto f : facets)
        for (int a : f)
            for (int b : f)
                pair[a][b] = 0;
    int edgeCount = 0;
    for (int a = 0; a < size; ++a)
        for (int b = a + 1; b < size; ++b)
            if (pair[a][b] < 0)
                pair[a][b] = pair[b][a] = ++edgeCount;
    // At each boundary side, record the opposite vertices of its two true
    // boundary triangles. A third common hull neighbor forms a separating disk
    // if its triangle occurs in a tetrahedralization.
    vector<vector<uint32_t>> boundaryTips(size, vector<uint32_t>(size));
    if (bridgeless)
        for (auto f : facets)
            for (int j = 0; j < 3; ++j) {
                int a = f[j], b = f[(j + 1) % 3], c = f[(j + 2) % 3];
                boundaryTips[a][b] |= uint32_t(1) << c;
                boundaryTips[b][a] |= uint32_t(1) << c;
            }
    vector<Term> terms;
    int count = 0;
    for (auto f : facets) {
        size_t start = terms.size();
        bool covered = false;
        for (int x = 0; x < size; ++x) {
            if (find(f.begin(), f.end(), x) != f.end())
                continue;
            if (bridgeless) {
                bool separating = false;
                for (int j = 0; j < 3; ++j) {
                    int a = f[j], b = f[(j + 1) % 3];
                    if (!pair[a][x] && !pair[b][x] &&
                        !(boundaryTips[a][b] & (uint32_t(1) << x)))
                        separating = true;
                }
                if (separating)
                    continue;
            }
            Triple missing{};
            int n = 0;
            for (int v : f)
                if (pair[v][x])
                    missing[n++] = pair[v][x];
            if (!n) {
                covered = true;
                break;
            }
            for (int j = 0; j < n; ++j)
                terms.push_back({missing[j], count, 6 / n});
        }
        if (covered)
            terms.resize(start);
        else
            ++count;
    }
    if (edgeCount < budget)
        return false;
    if (budget >= 6 && balanced(terms, count, edgeCount, budget, certificate))
        return true;
    vector<int> weights(count, 256), scores(edgeCount + 1), ranking(edgeCount), gains(count);
    for (int j = 0; j < edgeCount; ++j)
        ranking[j] = j + 1;
    for (int iteration = 0; iteration < 64; ++iteration) {
        fill(scores.begin(), scores.end(), 0);
        for (auto t : terms)
            scores[t.edge] += t.gain * weights[t.facet];
        partial_sort(ranking.begin(), ranking.begin() + budget, ranking.end(),
                     [&](int a, int b) { return scores[a] > scores[b]; });
        int capacity = 0, need = 0;
        for (int j = 0; j < budget; ++j)
            capacity += scores[ranking[j]];
        for (int w : weights)
            need += 6 * w;
        if (capacity < need) {
            if (certificate) {
                *certificate << "W ";
                for (int w : weights)
                    *certificate << w << ' ';
                *certificate << '\n';
            }
            return true;
        }
        fill(gains.begin(), gains.end(), 0);
        vector<bool> selected(edgeCount + 1);
        for (int j = 0; j < budget; ++j)
            selected[ranking[j]] = true;
        for (auto t : terms)
            if (selected[t.edge])
                gains[t.facet] += t.gain;
        int peak = 0;
        for (int f = 0; f < count; ++f) {
            weights[f] = max(1, weights[f] * (48 + 6 - gains[f]) / 48);
            peak = max(peak, weights[f]);
        }
        if (peak > 8192)
            for (auto &w : weights)
                w = max(1, w / 2);
    }
    return false;
}

int main(int argc, char **argv) {
    bool bridgeless = argc > 1 && string(argv[argc - 1]) == "--bridgeless";
    if (bridgeless)
        --argc;
    if (argc != 3 && argc != 4) {
        cerr << "usage: fast_budget INPUT.pc BUDGET [WEIGHTS.txt] [--bridgeless]\n";
        return 1;
    }
    ofstream certificate;
    if (argc == 4) {
        certificate.open(argv[3]);
        if (!certificate)
            throw runtime_error("cannot write certificate");
    }
    ifstream in(argv[1], ios::binary);
    string header(15, ' ');
    in.read(header.data(), header.size());
    if (header != ">>planar_code<<")
        throw runtime_error("bad header");
    int budget = stoi(argv[2]), total = 0, pending = 0;
    if (budget < 1 || budget > 10)
        throw runtime_error("unsupported budget");
    int n;
    while ((n = in.get()) != EOF) {
        if (n < 4 || n > 50)
            throw runtime_error("wrong order");
        vector<Triple> rotation(n);
        for (auto &r : rotation) {
            for (auto &v : r) {
                v = in.get() - 1;
                if (v < 0 || v >= n)
                    throw runtime_error("bad neighbor");
            }
            if (in.get() != 0)
                throw runtime_error("bad terminator");
        }
        ++total;
        if (!excluded(rotation, budget, argc == 4 ? &certificate : nullptr, bridgeless)) {
            ++pending;
            cout << "inconclusive " << total << "\n";
        }
    }
    cout << "tested " << total << ", inconclusive " << pending << '\n';
    return pending ? 2 : 0;
}
