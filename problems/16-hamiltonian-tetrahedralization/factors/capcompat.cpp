#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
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
long long records = 0, checks = 0, polygon_checks = 0;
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

bool connected(Mask region, const vector<Mask> &adj) {
  if (!region) return false;
  Mask visited = region & -region, pending = visited;
  while (pending) {
    int v = countr_zero(pending);
    pending ^= bit(v);
    Mask next = adj[v] & region & ~visited;
    visited |= next;
    pending |= next;
  }
  return visited == region;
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
  Mask universe = 0;
  for (auto f : triangles) universe |= face_mask(f);
  vector<int> apices;
  for (int v = 0; v < fresh; v++)
    if (at_vertex[v])
      apices.push_back(v);
  sort(apices.begin(), apices.end(), [&](int a, int b) {
    return popcount(at_vertex[a]) > popcount(at_vertex[b]);
  });
  for (int cap : caps) {
    checks++;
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
    Mask good = 0, cap_vertices = face_mask(triangles[cap]);
    bool outside = false;
    for (int v : apices) {
      if (!anchored(v, 0)) continue;
      good |= bit(v);
      // In any of these cases at least one successful apex must be outside Q.
      if ((good & deep_rim) || spans_axis(good) ||
          (good & cap_vertices) == cap_vertices) {
        outside = true;
        break;
      }
    }
    if (outside) continue;

    // If good is not contained in Q there is already an exterior solution.
    // Enumerate its possible supersets Q in the remaining case.
    Mask optional = universe & ~good & ~deep_rim;
    for (Mask sub = optional;; sub = (sub - 1) & optional) {
      Mask polygon = good | sub;
      if (popcount(polygon) >= 4 && !spans_axis(polygon) &&
          (polygon & cap_vertices) != cap_vertices) {
        Mask flat_faces = 0, covered = 0;
        for (int i = 0; i < n; i++) {
          Mask vs = face_mask(triangles[i]);
          if ((polygon & vs) == vs) {
            flat_faces |= bit(i);
            covered |= vs;
          }
        }
        bool peeled = true;
        for (Mask p = private_rim & polygon; p; p &= p - 1)
          if (popcount(at_vertex[countr_zero(p)] & flat_faces) >= 2) peeled = false;
        if (peeled && covered == polygon &&
            popcount(flat_faces) == popcount(polygon) - 2 && connected(flat_faces, adj)) {
          polygon_checks++;
          bool found = false;
          for (int v : apices)
            if ((polygon & bit(v)) && anchored(v, flat_faces)) {
              found = true;
              break;
            }
          if (!found) {
            cerr << "Uncovered cap " << cap << " of template " << records
                 << ", polygon vertex mask " << polygon << '\n';
            exit(1);
          }
        }
      }
      if (!sub) break;
    }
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
  int nf, ns, templates = 0;
  while (cin >> nf >> ns) {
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
    if (!cin) throw runtime_error("truncated template record");
    for (int m = -1; m < ns; m++)
      lengths(f, s, l, 0, m);
    templates++;
  }
  if (!cin.eof() || templates != 65)
    throw runtime_error("incomplete template stream");
  cout << templates << " templates, " << records << " expanded graphs, "
       << checks << " caps, " << polygon_checks << " flat patches checked after exterior tests\n";
}
