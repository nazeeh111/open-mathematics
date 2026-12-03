#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;
using Mask = uint64_t;
using Word = vector<int>;
using Triple = array<int, 3>;
constexpr array<array<int, 2>, 3> pairs = {{{0, 1}, {1, 2}, {2, 0}}};

Mask bit(int i) {
  if (i < 0 || i >= 64) throw runtime_error("mask overflow");
  return Mask{1} << i;
}

struct Choice {
  Word word;
  Triple counts;
};

struct Sphere {
  vector<int> label;                    // bits of the bases sharing an edge
  vector<Mask> adj;
  array<vector<int>, 3> arms, circles;  // from junction 3 to junction 4

  void join(int a, int b) {
    adj[a] |= bit(b);
    adj[b] |= bit(a);
  }

  Sphere(const array<Word, 3>& words, int u, int v) : label{0, 0, 0, u, v} {
    for (int i = 0; i < 3; ++i)
      for (int c : words[i]) {
        arms[i].push_back(label.size());
        label.push_back(c);
      }
    adj.resize(label.size());
    for (int i = 0; i < 3; ++i) {
      int last = 3;
      for (int f : arms[i]) {
        join(last, f);
        last = f;
      }
      join(last, 4);
      circles[i] = {3};
      circles[i].insert(circles[i].end(), arms[i].begin(), arms[i].end());
      circles[i].push_back(4);
      auto& back = arms[(i + 2) % 3];
      circles[i].insert(circles[i].end(), back.rbegin(), back.rend());
    }
    for (int f = 3; f < (int)label.size(); ++f)
      for (int b = 0; b < 3; ++b)
        if (label[f] & bit(b)) join(f, b);
  }

  // Used only on exact lengths. Each interval between marked faces around
  // one base is one corner, including the two marks as endpoint incidences.
  bool possible_intersections() const {
    vector<Mask> corners(label.size());
    int next = 0;
    for (int b = 0; b < 3; ++b) {
      const auto& row = circles[b];
      for (int i = 0; i < (int)row.size(); ++i) {
        if (!(label[row[i]] & bit(b))) continue;
        Mask corner = bit(next++);
        corners[b] |= corner;
        corners[row[i]] |= corner;
        int j = i;
        do {
          j = (j + 1) % row.size();
          corners[row[j]] |= corner;
        } while (!(label[row[j]] & bit(b)));
      }
    }
    for (int f = 0; f < (int)label.size(); ++f)
      for (int g = 0; g < f; ++g) {
        int common = popcount(corners[f] & corners[g]);
        if (common > 2 || (common == 2) != bool(adj[f] & bit(g))) return false;
      }
    return true;
  }

  // Return to the hub between disjoint exterior paths. Immediate reversal at
  // a single exterior face would reuse a terminal edge, so it is forbidden.
  bool extend(int hub, bool repeat_hub, Mask remaining, vector<int>& route) const {
    int head = route.back();
    bool just_left = route.size() >= 2 && route[route.size() - 2] == hub;
    bool can_close = head != hub && !just_left && (adj[head] & bit(hub));
    if (!remaining) {
      if (can_close) route.push_back(hub);
      return can_close;
    }
    Mask available = remaining | bit(head) | bit(hub);
    for (Mask m = remaining; m; m &= m - 1)
      if (popcount(adj[countr_zero(m)] & available) < 2) return false;
    for (Mask m = adj[head] & remaining; m; m &= m - 1) {
      int f = countr_zero(m);
      route.push_back(f);
      if (extend(hub, repeat_hub, remaining ^ bit(f), route)) return true;
      route.pop_back();
    }
    if (repeat_hub && can_close) {
      route.push_back(hub);
      if (extend(hub, repeat_hub, remaining, route)) return true;
      route.pop_back();
    }
    return false;
  }

  // Verify the witness without relying on the search's pruning or state.
  bool witness(int hub, bool repeat_hub) const {
    vector<int> route{hub};
    if (!extend(hub, repeat_hub, (bit(label.size()) - 1) ^ bit(hub), route)) return false;
    vector<int> visits(label.size());
    set<pair<int,int>> edges;
    if (route.front() != hub || route.back() != hub) throw runtime_error("open witness");
    for (size_t i = 1; i < route.size(); ++i) {
      int f = route[i - 1], g = route[i];
      if (!(adj[f] & bit(g)) || !edges.insert(minmax(f, g)).second)
        throw runtime_error("wrong or repeated edge");
      ++visits[f];
    }
    for (int f = 0; f < (int)visits.size(); ++f)
      if ((f != hub || !repeat_hub) && visits[f] != 1)
        throw runtime_error("wrong facet multiplicity");
    return true;
  }
};

struct Catalogue {
  int small;
  array<vector<Choice>, 3> options;
  array<Word, 3> words;
  long long discarded = 0, cycles = 0, mixed = 0;

  void generate(int arm, Word w, Triple counts) {
    options[arm].push_back({w, counts});
    if (w.size() == 7) return;
    auto [i,j] = pairs[arm];
    for (int c : {1 << i, 1 << j, (1 << i) | (1 << j)}) {
      if (!w.empty() && (w.back() & c & ~small)) continue;
      Triple next = counts;
      bool ok = true;
      for (int b : {i,j})
        if (c & bit(b)) {
          ++next[b];
          if ((small & bit(b)) && next[b] > 3) ok = false;
        }
      if (ok) {
        w.push_back(c);
        generate(arm, w, next);
        w.pop_back();
      }
    }
  }

  void test(int u, int v) {
    bool maybe_shortened = false;
    for (int i = 0; i < 3; ++i) {
      int pair_mask = (1 << pairs[i][0]) | (1 << pairs[i][1]);
      if (words[i].empty() && (u & v & ~small & pair_mask)) return;
      if (words[i].size() >= 6 && !(small & pair_mask)) maybe_shortened = true;
    }
    Sphere model(words, u, v);
    if (!maybe_shortened && !model.possible_intersections()) {
      ++discarded;
      return;
    }
    if (model.witness(3, false)) {
      ++cycles;
      return;
    }
    for (int b = 0; b < 3; ++b)
      if (model.witness(b, true)) {
        ++mixed;
        return;
      }
    cerr << "Uncovered model: small mask " << small << ", junctions " << u << ", " << v;
    for (const auto& w : words) {
      cerr << " [";
      for (int c : w) cerr << c;
      cerr << "]";
    }
    throw runtime_error("no witness");
  }

  void combine(int i, Triple counts, int allowed_u, int allowed_v, bool has_empty) {
    if (i == 3) {
      for (int u = 0; u < 8; ++u) for (int v = 0; v < 8; ++v) {
        if ((u & ~allowed_u) || (v & ~allowed_v)) continue;
        bool ok = true;
        for (int b = 0; b < 3; ++b) {
          int corners = counts[b] + bool(u & bit(b)) + bool(v & bit(b));
          if (corners < 3 || ((small & bit(b)) && corners != 3)) ok = false;
        }
        if (ok) test(u, v);
      }
      return;
    }
    for (const auto& [w,n] : options[i]) {
      if (w.empty() && has_empty) continue;
      Triple next = counts;
      bool ok = true;
      for (int b = 0; b < 3; ++b) {
        next[b] += n[b];
        if ((small & bit(b)) && next[b] > 3) ok = false;
      }
      if (!ok) continue;
      words[i] = w;
      int u = allowed_u, v = allowed_v;
      if (!w.empty()) {
        u &= ~(w.front() & ~small);
        v &= ~(w.back() & ~small);
      }
      combine(i + 1, next, u, v, has_empty || w.empty());
    }
  }

  void run() {
    for (int i = 0; i < 3; ++i) generate(i, {}, {});
    combine(0, {}, 7, 7, false);
  }
};

int main() {
  cout << "triangular bases  exact incidences discarded  ordinary cycles  mixed witnesses\n";
  for (int k = 0; k <= 3; ++k) {
    Catalogue c{};
    c.small = (1 << k) - 1;
    c.run();
    cout << k << " " << c.discarded << " " << c.cycles << " " << c.mixed << '\n';
  }
}
