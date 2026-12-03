#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Mask = uint64_t;
using Pattern = array<int, 6>;

// An arm is indexed by its two junctions. Its two bases are complementary.
constexpr array<pair<int,int>,6> arms = {{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
Mask bit(int i) {
  if (i < 0 || i >= 64) throw runtime_error("mask overflow");
  return Mask{1} << i;
}

int length(int code) { return code < 0 ? 0 : 1 + code/2; }

pair<int,int> bases(int arm) {
  auto [u,v] = arms[arm];
  vector<int> out;
  for (int i = 0; i < 4; ++i) if (i != u && i != v) out.push_back(i);
  return {out[0], out[1]};
}

struct Image { int arm, code; };
array<array<array<Image,9>,6>,24> images;

// Relabel junctions and bases together. Reversing an even-length arm
// exchanges its first and last labels; reversing an odd-length arm does not.
void prepare_permutations() {
  array<int,4> p = {0,1,2,3};
  int id = 0;
  do {
    for (int i = 0; i < 6; ++i) {
      auto [u,v] = arms[i];
      auto [a,b] = bases(i);
      pair<int,int> endpoints = minmax(p[u], p[v]);
      int target = find(arms.begin(), arms.end(), endpoints) - arms.begin();
      images[id][i][0] = {target, -1};   // an empty arm has no starting label
      for (int c = 0; c < 8; ++c) {
        bool change = p[u] > p[v] && length(c)%2 == 0;
        int first = p[(bool(c%2) != change) ? b : a];
        images[id][i][c+1] = {target, 2*(length(c)-1) + (first == bases(target).second)};
      }
    }
    ++id;
  } while (next_permutation(p.begin(), p.end()));
}

Pattern canonical(const Pattern& p) {
  Pattern best = p;
  for (const auto& perm : images) {
    Pattern target{};
    for (int i = 0; i < 6; ++i) {
      auto [k,c] = perm[i][1+p[i]];
      target[k] = c;
    }
    best = min(best, target);
  }
  return best;
}

struct Graph {
  vector<Mask> adj;
  Mask full;
  explicit Graph(const Pattern& p) {
    // 0..3 are bases, 4..7 are junctions. Each remaining node is a triangle.
    int n = 8;
    for (int c : p) n += length(c);
    full = bit(n) - 1;
    adj.resize(n);
    int fresh = 8;
    auto join = [&](int a, int b) { adj[a] |= bit(b); adj[b] |= bit(a); };
    for (int i = 0; i < 6; ++i) {
      auto [u,v] = arms[i];
      auto [a,b] = bases(i);
      int prev = u+4;
      for (int j = 0; j < length(p[i]); ++j) {
        join(prev, fresh);
        join((p[i]+j)%2 ? b : a, fresh);
        prev = fresh++;
      }
      join(prev, v+4);
    }
  }

  // Only the hub may repeat. An immediate return would use its edge twice.
  // Earlier contacts cannot recur once their nonhub endpoints have been used.
  bool extend(int hub, int head, Mask rem, bool from_hub, vector<int>& route,
              set<pair<Mask,int>>& failed) const {
    bool can_close = head != hub && !from_hub && (adj[head] & bit(hub));
    if (!rem) {
      if (can_close) route.push_back(hub);
      return can_close;
    }
    pair<Mask,int> state = {rem, 2*head + from_hub};
    if (failed.contains(state)) return false;
    Mask available = rem | bit(head) | bit(hub);
    for (Mask t = rem; t; t &= t-1)
      if (popcount(adj[countr_zero(t)] & available) < 2) return false;
    for (Mask t = adj[head] & rem; t; t &= t-1) {
      int x = countr_zero(t);
      route.push_back(x);
      if (extend(hub, x, rem ^ bit(x), head == hub, route, failed)) return true;
      route.pop_back();
    }
    if (can_close) {
      route.push_back(hub);
      if (extend(hub, hub, rem, false, route, failed)) return true;
      route.pop_back();
    }
    failed.insert(state);
    return false;
  }

  bool witness() const {
    for (int h = 0; h < 4; ++h) {
      vector<int> route{h};
      set<pair<Mask,int>> failed;
      if (!extend(h, h, full ^ bit(h), false, route, failed)) continue;
      vector<int> seen(adj.size());
      set<pair<int,int>> edges;
      if (route.front() != h || route.back() != h) throw runtime_error("closure");
      for (size_t j = 1; j < route.size(); ++j) {
        int u = route[j-1], v = route[j];
        if (!(adj[u] & bit(v)) || !edges.insert(minmax(u,v)).second)
          throw runtime_error("edge");
        ++seen[u];
      }
      for (int j = 0; j < (int)seen.size(); ++j)
        if (j != h && seen[j] != 1) throw runtime_error("coverage");
      return true;
    }
    return false;
  }
};

map<pair<Pattern,int>,bool> memo;
int resolved = 0, impossible = 0, splits = 0;

int growth_mask(const Pattern& p) {
  int grow = 0;
  for (int i = 0; i < 6; ++i) if (length(p[i]) >= 3) grow |= bit(i);
  return grow;
}

int incident_growth(int base, int grow) {
  int out = 0;
  for (int i = 0; i < 6; ++i) {
    auto [a,b] = bases(i);
    if ((a == base || b == base) && (grow & bit(i))) out |= bit(i);
  }
  return out;
}

bool refine(Pattern p, int grow) {
  auto state = make_pair(p,grow);
  if (auto it = memo.find(state); it != memo.end()) return it->second;
  Graph g(p);
  int choice = 0, least = numeric_limits<int>::max();
  for (int b = 0; b < 4; ++b) {
    if (popcount(g.adj[b]) >= 3) continue;
    int options = incident_growth(b,grow);
    if (!options) {
      ++impossible;
      return memo[state] = true;
    }
    int count = popcount(unsigned(options));
    if (count < least) { least = count; choice = options; }
  }
  if (g.witness()) { ++resolved; return memo[state] = true; }
  if (!choice) return memo[state] = false;
  int i = countr_zero(unsigned(choice));
  ++splits;
  bool exact = refine(p, grow ^ bit(i));
  p[i] += 4;                         // two extra alternating triangles
  return memo[state] = refine(p, grow) && exact;
}

string classify(const Pattern& p) {
  Graph g(p);
  bool deficient = false, viable = true;
  int grow = growth_mask(p);
  for (int b = 0; b < 4; ++b) if (popcount(g.adj[b]) < 3) {
    deficient = true;
    if (!incident_growth(b, grow)) viable = false;
  }
  bool found = g.witness();
  if (!deficient) {
    if (!found) throw runtime_error("unresolved coarse pattern");
    return "exact-pass";
  }
  if (viable && !found && !refine(p, grow))
    throw runtime_error("unresolved refined pattern");
  return string("low-") + (viable ? "growable-" : "never-valid-") + (found ? "pass" : "fail");
}

int main() {
  prepare_permutations();
  map<Pattern,string> previous;
  map<string,int> labeled, classes;
  for (int code = 0; code < 531441; ++code) {
    Pattern p;
    int digits = code;
    for (int i = 0; i < 6; ++i) {
      p[i] = digits % 9 - 1;
      digits /= 9;
    }
    p = canonical(p);
    if (!previous.contains(p)) {
      previous[p] = classify(p);
      ++classes[previous[p]];
    }
    ++labeled[previous[p]];
  }
  cout << "Refinements: resolved " << resolved << " impossible " << impossible
       << " split " << splits << '\n';
  for (const auto& [name,num] : labeled)
    cout << name << " " << num << " labeled " << classes[name] << " canonical\n";
}
