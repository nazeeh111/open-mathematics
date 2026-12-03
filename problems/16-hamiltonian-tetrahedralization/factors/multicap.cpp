#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using namespace std;
using Face = array<int, 3>;
using Strip = array<int, 5>;
using Mask = uint64_t;
using Edge = array<int, 2>;
Face tri(int a, int b, int c) {
  Face f{a, b, c};
  sort(f.begin(), f.end());
  return f;
}
Edge edge(int a, int b) { return {min(a, b), max(a, b)}; }
Mask bit(int i) {
  if (i < 0 || i >= 64) throw runtime_error("mask index out of range");
  return Mask(1) << i;
}
array<Edge, 3> axes;
vector<array<int, 4>> original;
long long cell_caps = 0;
long long records = 0, checks = 0, family_states = 0;
bool has_path_from(const vector<Mask> &adj, int t, Mask left) {
  if (!left)
    return true;
  Mask available = left | bit(t);
  int ends = 0;
  for (auto s = left; s; s &= s - 1) {
    int d = popcount(available & adj[countr_zero(s)]);
    if (d == 0 || (d == 1 && ++ends > 1))
      return false;
  }
  for (Mask s = left & adj[t]; s; s &= s - 1) {
    int v = countr_zero(s);
    if (has_path_from(adj, v, left ^ bit(v)))
      return true;
  }
  return false;
}
Mask face_mask(const Face &f) {
  return bit(f[0]) | bit(f[1]) | bit(f[2]);
}

bool spans_axis(Mask vertices) {
  for (auto [a, b] : axes)
    if ((vertices & bit(a)) && (vertices & bit(b))) return true;
  return false;
}

void examine(vector<Face> triangles, const vector<Strip> &strips,
             const vector<int> &counts, int marked) {
  vector<int> caps;
  int fresh = 0;
  Mask private_rim = 0, deep_rim = 0;
  for (auto f : triangles)
    fresh = max(fresh, f[2] + 1);
  vector<Face> unchanged;
  for (auto f : triangles) {
    bool belongs = false;
    for (auto s : strips)
      if (binary_search(f.begin(), f.end(), s[0]))
        belongs = true;
    if (!belongs)
      unchanged.push_back(f);
  }
  vector<Mask> cells;
  Mask old_centers = 0;
  for (auto strip : strips) old_centers |= bit(strip[0]);
  for (auto cell : original) {
    Mask vertices = 0;
    for (int v : cell) vertices |= bit(v);
    if (!(vertices & old_centers)) cells.push_back(vertices);
  }
  triangles = unchanged;
  if (marked < 0)
    for (int i = 0; i < (int)triangles.size(); i++)
      caps.push_back(i);
  for (int j = 0; j < (int)strips.size(); j++) {
    auto [c, p, q, x, y] = strips[j];
    vector<int> rim{x};
    for (int k = 1; k < counts[j]; k++) {
      private_rim |= bit(fresh);
      rim.push_back(fresh++);
    }
    rim.push_back(y);
    for (int k = 2; k <= counts[j] - 2; k++) deep_rim |= bit(rim[k]);
    for (int k = 0; k < counts[j]; k++)
      cells.push_back(bit(p) | bit(q) | bit(rim[k]) | bit(rim[k + 1]));
    for (int k = 0; k < counts[j]; k++)
      for (int pole : {p, q}) {
        if (marked == j && k <= 5 && counts[j] - 1 - k <= 5)
          caps.push_back(triangles.size());
        triangles.push_back(tri(pole, rim[k], rim[k + 1]));
      }
  }
  if (caps.empty())
    return;
  records++;
  int n = triangles.size();
  if (n > 62)
    throw runtime_error("mask");
  vector<Mask> adj(n), at_vertex(fresh);
  map<Edge, vector<int>> incident;
  for (int i = 0; i < n; i++) {
    for (int a : triangles[i])
      at_vertex[a] |= bit(i);
    for (int a = 0; a < 3; a++)
      incident[edge(triangles[i][a], triangles[i][(a + 1) % 3])].push_back(i);
  }
  for (auto const &[e, v] : incident) {
    if (v.size() != 2)
      throw runtime_error("bad edge");
    adj[v[0]] |= bit(v[1]);
    adj[v[1]] |= bit(v[0]);
  }
  vector<int> apices;
  for (int v = 0; v < fresh; v++)
    if (at_vertex[v])
      apices.push_back(v);
  sort(apices.begin(), apices.end(), [&](int a, int b) {
    return popcount(at_vertex[a]) > popcount(at_vertex[b]);
  });
  vector<Mask> cell_adj(cells.size());
  for (int i = 0; i < (int)cells.size(); ++i)
    for (int j = 0; j < (int)cells.size(); ++j)
      if (popcount(cells[i] & cells[j]) == 3) cell_adj[i] |= bit(j);

  vector<int> unsolved;
  for (int cap : caps) {
    checks++;
    Mask face = face_mask(triangles[cap]);
    int owner = -1;
    for (int i = 0; i < (int)cells.size(); ++i) {
      if ((face & cells[i]) != face) continue;
      if (owner >= 0) throw runtime_error("multiple owners");
      owner = i;
    }
    if (owner < 0) throw runtime_error("missing owner");
    if (has_path_from(cell_adj, owner, (bit(cells.size()) - 1) ^ bit(owner)))
      cell_caps++;
    else
      unsolved.push_back(cap);
  }
  if (unsolved.empty()) return;

  struct Flat { Mask faces, vertices; };
  vector<Flat> flats;
  set<Mask> seen;
  // Build triangulated subpolygons by adding one triangle along a side.
  auto grow = [&](auto&& self, Mask nodes, Mask vertices) -> void {
    if (!seen.insert(nodes).second) return;
    if ((vertices & deep_rim) || spans_axis(vertices)) return;
    for (Mask s = vertices & private_rim; s; s &= s - 1)
      if (popcount(nodes & at_vertex[countr_zero(s)]) > 1) return;
    if (popcount(nodes) != popcount(vertices) - 2) return;
    for (int i = 0; i < n; i++)
      if (!(nodes & bit(i)) && !(face_mask(triangles[i]) & ~vertices)) return;
    if (popcount(nodes) > 1) flats.push_back({nodes, vertices});

    Mask frontier = 0;
    for (Mask s = nodes; s; s &= s - 1) frontier |= adj[countr_zero(s)];
    for (Mask s = frontier & ~nodes; s; s &= s - 1) {
      int k = countr_zero(s);
      self(self, nodes | bit(k), vertices | face_mask(triangles[k]));
    }
  };
  for (int i = 0; i < n; i++) grow(grow, bit(i), face_mask(triangles[i]));

  auto compatible = [&](Flat a, Flat b) {
    if (a.faces & b.faces) return false;
    Mask intersection = a.vertices & b.vertices;
    if (popcount(intersection) < 2) return true;
    if (popcount(intersection) > 2) return false;
    int x = countr_zero(intersection);
    int y = countr_zero(intersection ^ bit(x));
    Mask common = at_vertex[x] & at_vertex[y];
    return (common & a.faces) && (common & b.faces);
  };
  for (int cap : unsolved) {
    Mask all_faces = bit(n) - 1;
    auto anchored = [&](int v, Mask flat_faces) {
      Mask live = all_faces & ~at_vertex[v] & ~flat_faces;
      int start = cap;
      if (at_vertex[v] & bit(cap)) {
        vector<int> opposite;
        for (int a : triangles[cap])
          if (a != v) opposite.push_back(a);
        const auto &pair = incident.at(edge(opposite[0], opposite[1]));
        start = pair[0] == cap ? pair[1] : pair[0];
      }
      return (live & bit(start)) && has_path_from(adj, start, live ^ bit(start));
    };
    vector<int> available;
    for (int i = 0; i < (int)flats.size(); ++i)
      if (!(flats[i].faces & bit(cap))) available.push_back(i);
    vector<int> chosen;
    vector<map<Mask, bool>> cache(fresh);
    auto covered = [&](auto&& self, const vector<int>& options) -> bool {
      family_states++;
      vector<int> best;
      bool found_apex = false;
      for (int v : apices) {
        Mask deletion = 0;
        for (int j : chosen)
          if (flats[j].vertices & bit(v)) deletion |= flats[j].faces;
        auto &memo = cache[v];
        if (!memo.count(deletion)) memo[deletion] = anchored(v, deletion);
        if (!memo[deletion]) continue;

        // The current cone survives every completion that adds none of these.
        vector<int> branches;
        for (int j : options)
          if ((flats[j].vertices & bit(v)) && (flats[j].faces & ~at_vertex[v]))
            branches.push_back(j);
        if (branches.empty()) return true;
        if (!found_apex || branches.size() < best.size()) best = branches;
        found_apex = true;
      }
      if (!found_apex) {
        cerr << "Uncovered graph " << records << ", cap " << cap << ", flat face masks";
        for (int j : chosen) cerr << ' ' << flats[j].faces;
        cerr << '\n';
        return false;
      }
      // Group completions by the first possible blocking facet they contain.
      set<int> earlier;
      for (int j : best) {
        vector<int> next;
        for (int k : options)
          if (!earlier.count(k) && compatible(flats[j], flats[k])) next.push_back(k);
        chosen.push_back(j);
        if (!self(self, next)) return false;
        chosen.pop_back();
        earlier.insert(j);
      }
      return true;
    };
    if (!covered(covered, available)) exit(1);
  }
}
void lengths(const vector<Face> &triangles, const vector<Strip> &strips,
             vector<int> &counts, int j, int mark) {
  if (j == (int)strips.size()) {
    examine(triangles, strips, counts, mark);
    return;
  }
  for (counts[j] = 2; counts[j] <= (j == mark ? 11 : 6); counts[j]++)
    lengths(triangles, strips, counts, j + 1, mark);
}
int main() {
  int nf, ns, nc, templates = 0;
  while (cin >> nf >> ns >> nc) {
    vector<Face> f(nf);
    vector<Strip> s(ns);
    vector<int> l(ns);
    for (auto &v : f)
      for (auto &x : v)
        cin >> x;
    for (auto &v : s)
      for (auto &x : v)
        cin >> x;
    for (auto &axis : axes) cin >> axis[0] >> axis[1];
    original.resize(nc);
    for (auto &cell : original)
      for (auto &v : cell) cin >> v;
    if (!cin) throw runtime_error("truncated template record");
    for (int m = -1; m < ns; m++)
      lengths(f, s, l, 0, m);
    templates++;
  }
  if (!cin.eof() || templates != 65)
    throw runtime_error("incomplete template stream");
  cout << templates << " templates, " << records << " expanded graphs, "
       << checks << " caps, " << cell_caps << " original-cell paths, "
       << family_states << " facet-family search states\n";
}
