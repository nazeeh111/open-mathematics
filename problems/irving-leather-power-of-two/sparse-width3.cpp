// Enumerate chain comparisons sufficient to break forbidden rotation intervals.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using Bits = std::uint32_t;
const int MAXN = 28;
struct Relation {
  int a, b;
};
struct State {
  std::array<Bits, MAXN> pred{}, denied{}, inc{};
  std::vector<std::uint64_t> tuples, pending;
};
struct Clause {
  std::vector<Relation> choices;
  double score;
};

class Test {
  std::vector<int> len, first, chain;
  int n = 0, width, k, cutoff;
  std::vector<Clause> clauses;
  std::array<std::array<std::vector<std::uint64_t>, MAXN>, MAXN> killed;
  std::array<std::array<std::vector<std::pair<int, std::uint64_t>>, MAXN>, MAXN>
      covered;
  Bits chainmask[3]{};
  int cap6[29][29]{};
  std::array<std::vector<std::uint64_t>, MAXN> fibers;
  static int bit_count(std::uint64_t x) { return __builtin_popcountll(x); }
  static bool has(Bits x, int i) { return x & (Bits{1} << i); }
  void build_boxes(const std::vector<int> &dims, int pos,
                   std::vector<int> &offset) {
    if (pos < width) {
      if (!dims[pos]) {
        offset[pos] = 0;
        build_boxes(dims, pos + 1, offset);
        return;
      }
      for (int a = 0; a + dims[pos] <= len[pos]; ++a) {
        offset[pos] = a;
        build_boxes(dims, pos + 1, offset);
      }
      return;
    }
    Clause cl{};
    for (int i = 0; i < width; ++i)
      for (int j = 0; j < width; ++j)
        if (i != j) {
          if (!dims[i] || !dims[j])
            continue;
          if (offset[i] == len[i] || offset[j] + dims[j] == 0)
            continue;
          int a = first[i] + offset[i], b = first[j] + offset[j] + dims[j] - 1;
          cl.choices.push_back({a, b});
        }
    if (cl.choices.empty())
      return;
    // Order rectangles by their loss on the unconstrained grid.
    auto loss = [&](Relation r) {
      return double(k) * (r.a - first[chain[r.a]] + 1) *
             (first[chain[r.b]] + len[chain[r.b]] - r.b) /
             ((len[chain[r.a]] + 1) * (len[chain[r.b]] + 1));
    };
    std::sort(cl.choices.begin(), cl.choices.end(),
              [&](auto u, auto v) { return loss(u) < loss(v); });
    cl.score = loss(cl.choices.front());
    clauses.push_back(cl);
  }
  bool add(State &s, Relation r) {
    Bits below = s.pred[r.a];
    for (int j = 0; j < n; ++j)
      if (has(s.pred[j], r.b)) {
        if (s.denied[j] & below || has(below, j))
          return false;
        Bits added = below & ~s.pred[j];
        s.pred[j] |= below;
        while (added) {
          int i = __builtin_ctz(added);
          added &= added - 1;
          s.inc[i] &= ~(Bits{1} << j);
          s.inc[j] &= ~(Bits{1} << i);
          for (auto [word, mask] : covered[i][j])
            s.pending[word] &= ~mask;
          auto &x = killed[i][j];
          for (size_t q = 0; q < x.size(); ++q)
            s.tuples[q] &= ~x[q];
        }
      }
    return true;
  }
  void forbid(State &s, Relation r) {
    // If a is not below b, no successor of a can be below a predecessor of b.
    Bits above = 0;
    for (int i = 0; i < n; ++i)
      if (has(s.pred[i], r.a))
        above |= Bits{1} << i;
    for (int j = 0; j < n; ++j)
      if (has(s.pred[r.b], j))
        s.denied[j] |= above;
  }
  bool dfs(State s) {
    ++visits;
    int count = 0;
    for (auto word : s.tuples)
      count += bit_count(word);
    if (count <= cutoff)
      return true;
    int excess[3]{};
    for (int i = 0; i < n; ++i) {
      int c = chain[i];
      int b = bit_count(s.inc[i] & chainmask[(c + 1) % 3]);
      int d = bit_count(s.inc[i] & chainmask[(c + 2) % 3]);
      if ((b + 1) * (d + 1) <= cap6[b][d])
        continue;
      int available = 0;
      for (size_t w = 0; w < s.tuples.size(); ++w)
        available += bit_count(s.tuples[w] & fibers[i][w]);
      excess[c] += std::max(0, available - cap6[b][d]);
      if (count - excess[c] <= cutoff)
        return true;
    }
    int min_count = 100;
    const Clause *best = nullptr;
    int tested = 0;
    for (size_t word = 0; word < s.pending.size() && tested < 16; ++word) {
      auto open = s.pending[word];
      while (open && tested++ < 16) {
        int ix = __builtin_ctzll(open);
        open &= open - 1;
        const auto &cl = clauses[64 * word + ix];
        int options = 0;
        for (auto r : cl.choices)
          if (!has(s.denied[r.b], r.a) && !has(s.pred[r.a], r.b))
            ++options;
        if (!options)
          return true;
        if (options < min_count) {
          min_count = options;
          best = &cl;
        }
      }
    }
    if (!best) {
      remaining = count;
      return false;
    }
    for (auto r : best->choices) {
      if (has(s.denied[r.b], r.a) || has(s.pred[r.a], r.b))
        continue;
      State child = s;
      if (add(child, r) && !dfs(std::move(child)))
        return false;
      forbid(s, r);
    }
    return true;
  }

public:
  unsigned long long visits = 0;
  int remaining = 0;
  Test(std::vector<int> l, int threshold)
      : len(l), width(l.size()), k(1), cutoff(threshold) {
    for (int i = 0; i < width; ++i) {
      first.push_back(n);
      n += len[i];
      chain.insert(chain.end(), len[i], i);
      k *= 1 + len[i];
    }
  }
  bool run() {
    if (k <= cutoff)
      return true;
    State root;
    root.tuples.assign((k + 63) / 64, ~std::uint64_t{0});
    if (k % 64)
      root.tuples.back() = (std::uint64_t{1} << (k % 64)) - 1;
    for (int a = 0; a < n; ++a)
      for (int b = 0; b < n; ++b)
        if (chain[a] != chain[b])
          killed[a][b].assign(root.tuples.size(), 0);
    for (int i = 0; i < n; ++i) {
      fibers[i].assign(root.tuples.size(), 0);
      chainmask[chain[i]] |= Bits{1} << i;
    }
    for (int i = 0; i < n; ++i)
      root.inc[i] = ((Bits{1} << n) - 1) & ~chainmask[chain[i]];
    for (int a = 0; a <= 28; ++a)
      for (int b = 0; b <= 28; ++b) {
        int best = 0;
        for (int u = 0; u <= a; ++u)
          for (int v = 0; v <= b && u + v <= 15; ++v) {
            // Each row has at most five incomparable entries (a 1x6 box would
            // require 7 men). Each pair of successive rows overlaps in at most
            // two entries; every incomparable column's row indices form an
            // interval, so total row lengths are at most v+2(u-1).
            int area =
                std::min({u * v, 5 * u, 5 * v, v + 2 * std::max(0, u - 1),
                          u + 2 * std::max(0, v - 1)});
            best = std::max(best, 1 + u + v + area);
          }
        cap6[a][b] = best;
      }
    for (int t = 0; t < k; ++t) {
      std::vector<int> v;
      int z = t;
      for (int l : len) {
        v.push_back(z % (l + 1) - 1);
        z /= l + 1;
      }
      for (int j = 0; j < 3; ++j)
        if (v[j] >= 0)
          fibers[first[j] + v[j]][t / 64] |= std::uint64_t{1} << (t % 64);
      for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
          if (chain[a] != chain[b] && v[chain[a]] >= 0 &&
              v[chain[a]] <= a - first[chain[a]] &&
              v[chain[b]] >= b - first[chain[b]])
            killed[a][b][t / 64] |= std::uint64_t{1} << (t % 64);
    }
    for (int i = 0; i < n; ++i)
      for (int j = first[chain[i]]; j <= i; ++j)
        root.pred[i] |= Bits{1} << j;
    const int h[] = {0, 2, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6,
                     6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8};
    std::vector<int> off(width);
    for (int t = 0; t < k; ++t) {
      int z = t, cost = 0;
      std::vector<int> d;
      bool ok = true;
      for (int l : len) {
        int x = z % (l + 1);
        z /= l + 1;
        d.push_back(x);
        cost += h[x];
      }
      if (cost <= 8 || !ok)
        continue;
      for (int x : d)
        if (x && cost - h[x] + h[x - 1] > 8)
          ok = false;
      if (ok)
        build_boxes(d, 0, off);
    }
    std::sort(clauses.begin(), clauses.end(),
              [](const auto &a, const auto &b) { return a.score > b.score; });
    root.pending.assign((clauses.size() + 63) / 64, ~std::uint64_t{0});
    if (clauses.size() % 64)
      root.pending.back() = (std::uint64_t{1} << (clauses.size() % 64)) - 1;
    for (size_t k = 0; k < clauses.size(); ++k)
      for (auto rel : clauses[k].choices) {
        auto &v = covered[rel.a][rel.b];
        int w = k / 64;
        if (v.empty() || v.back().first != w)
          v.emplace_back(w, 0);
        v.back().second |= std::uint64_t{1} << (k % 64);
      }
    return dfs(root);
  }
};
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  int threshold = std::atoi(argv[1]);
  std::vector<int> lens;
  int total = 0;
  for (int i = 2; i < 5; ++i) {
    int length = std::atoi(argv[i]);
    if (length < 1 || length > MAXN)
      return 2;
    lens.push_back(length);
    total += length;
  }
  if (total > MAXN || threshold < 1)
    return 2;
  Test solver(lens, threshold);
  bool ok = solver.run();
  std::cout << (ok ? "pass" : "loose") << " " << solver.visits << " "
            << solver.remaining << '\n';
  return ok ? 0 : 1;
}
