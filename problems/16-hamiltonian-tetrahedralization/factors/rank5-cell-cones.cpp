#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using namespace std;
using Mask = __uint128_t;
unsigned population(Mask x) {
  return popcount(uint64_t(x)) + popcount(uint64_t(x >> 64));
}
int lowest_index(Mask x) {
  return uint64_t(x) ? countr_zero(uint64_t(x))
                     : 64 + countr_zero(uint64_t(x >> 64));
}
using Face = array<int, 3>;
using Strip = array<int, 5>;
using Edge = array<int, 2>;
Mask bit(int i) {
  if (i >= 128)
    throw runtime_error("mask");
  return Mask{1} << i;
}
Mask mask(Face f) { return bit(f[0]) | bit(f[1]) | bit(f[2]); }
struct Patch {
  Mask vertex_masks, faces;
};
struct ConeTest {
  vector<Face> f;
  vector<Edge> axes;
  vector<Strip> strips;
  vector<int> len;
  int id;
  long long cases = 0, searches = 0, invalid = 0, refined_profiles = 0;
  bool refined = false;
  vector<Mask> adj, incident_faces, vertex_masks;
  Mask universe, eligible_apices, private_rim, deep_rim, all_triangles;
  vector<Patch> patch;
  map<Mask, bool> traceable;
  set<vector<int>> tested;
  bool path(int head, Mask left) {
    if (!left)
      return true;
    int ends = 0;
    Mask available = left | bit(head);
    for (Mask s = left; s; s &= s - 1) {
      int d = population(adj[lowest_index(s)] & available);
      if (!d || (d == 1 && ++ends > 1))
        return false;
    }
    for (Mask s = adj[head] & left; s; s &= s - 1) {
      int x = lowest_index(s);
      if (path(x, left ^ bit(x)))
        return true;
    }
    return false;
  }
  bool trace(Mask live) {
    auto it = traceable.find(live);
    if (it != traceable.end())
      return it->second;
    vector<int> starts, forced;
    for (Mask s = live; s; s &= s - 1) {
      int i = lowest_index(s);
      starts.push_back(i);
      if (population(adj[i] & live) <= 1)
        forced.push_back(i);
    }
    if (!forced.empty())
      starts = {forced[0]};
    bool found = false;
    if (forced.size() <= 2)
      for (int v : starts)
        if (path(v, live ^ bit(v))) {
          found = true;
          break;
        }
    traceable[live] = found;
    return found;
  }
  bool valid(Mask verts) {
    for (auto [a, b] : axes)
      if ((verts & bit(a)) && (verts & bit(b)))
        return false;
    return true;
  }
  void polygons() {
    patch.clear();
    set<Mask> seen;
    vector<Mask> queue;
    for (int i = 0; i < (int)vertex_masks.size(); i++)
      if (!(vertex_masks[i] & deep_rim))
        queue.push_back(bit(i));
    for (auto z : queue)
      seen.insert(z);
    for (size_t j = 0; j < queue.size(); j++) {
      Mask z = queue[j], nodes = 0, near = 0;
      for (Mask s = z; s; s &= s - 1) {
        int i = lowest_index(s);
        nodes |= vertex_masks[i];
        near |= adj[i];
      }
      if (population(z) > 1) {
        Mask induced = 0;
        for (int i = 0; i < (int)vertex_masks.size(); i++)
          if ((vertex_masks[i] & nodes) == vertex_masks[i])
            induced |= bit(i);
        // A long gap modeled by one column can create an artificial
        // all-corner triangle outside the original flat disk.
        if (induced == z ||
            (!refined && find(len.begin(), len.end(), 3) != len.end()))
          patch.push_back({nodes, z});
      }
      for (Mask s = near & ~z; s; s &= s - 1) {
        int i = lowest_index(s);
        Mask more = vertex_masks[i] & ~nodes;
        if (population(more) != 1 || (vertex_masks[i] & deep_rim) ||
            !valid(nodes | more))
          continue;
        bool ok = true;
        for (Mask t = vertex_masks[i] & private_rim; t; t &= t - 1)
          if (incident_faces[lowest_index(t)] & z)
            ok = false;
        if (ok && seen.insert(z | bit(i)).second)
          queue.push_back(z | bit(i));
      }
    }
  }
  bool coexist(int i, int j) {
    auto a = patch[i], b = patch[j];
    Mask both = a.vertex_masks & b.vertex_masks;
    if ((a.faces & b.faces) || population(both) > 2)
      return false;
    if (population(both) == 2) {
      int x = lowest_index(both), y = lowest_index(both & (both - 1));
      if (population(a.faces & incident_faces[x] & incident_faces[y]) != 1 ||
          population(b.faces & incident_faces[x] & incident_faces[y]) != 1)
        return false;
    }
    return true;
  }
  // Every extension that breaks a presently successful cone must add at
  // least one patch in its option set. Intersecting these case splits is
  // handled recursively by checking the remaining successful apices.
  bool safe(vector<int> chosen, const vector<int> &available) {
    vector<int> key = chosen;
    sort(key.begin(), key.end());
    if (!tested.insert(key).second)
      return true;
    searches++;
    vector<int> best;
    bool cone = false;
    for (Mask s = eligible_apices; s; s &= s - 1) {
      int v = lowest_index(s);
      Mask live = all_triangles & ~incident_faces[v];
      for (int j : chosen)
        if (patch[j].vertex_masks & bit(v))
          live &= ~patch[j].faces;
      if (!trace(live))
        continue;
      cone = true;
      vector<int> options;
      for (int j : available)
        if ((patch[j].vertex_masks & bit(v)) && (live & patch[j].faces))
          options.push_back(j);
      if (options.empty())
        return true;
      if (best.empty() || options.size() < best.size())
        best = options;
    }
    if (!cone) {
      if (refined) {
        cerr << "uncovered model " << id << " lengths";
        for (int l : len)
          cerr << " " << l;
        cerr << " faces";
        for (int j : chosen)
          cerr << " " << uint64_t(patch[j].faces >> 64) << ":"
               << uint64_t(patch[j].faces);
        cerr << '\n';
      }
      return false;
    }
    for (int j : best) {
      vector<int> next;
      for (int k : available)
        if (k != j && coexist(j, k))
          next.push_back(k);
      chosen.push_back(j);
      if (!safe(chosen, next))
        return false;
      chosen.pop_back();
    }
    return true;
  }
  bool examine() {
    cases++;
    int fresh = 0;
    for (auto t : f)
      for (int a : t)
        fresh = max(fresh, a + 1);
    vector<Face> triangles;
    Mask obsolete = 0;
    for (auto s : strips)
      obsolete |= bit(s[0]);
    for (auto t : f)
      if (!(mask(t) & obsolete))
        triangles.push_back(t);
    private_rim = deep_rim = 0;
    // A private rim apex can lift through a growing gap when at least one
    // internal column avoids it. In a refined length-three or four model
    // the length is exact; longer growing models have at least three such
    // columns.
    Mask unsuitable = 0;
    for (int j = 0; j < (int)strips.size(); j++) {
      auto [old, p, q, x, y] = strips[j];
      int m = len[j];
      vector<int> rim{x};
      for (int k = 1; k < m; k++) {
        private_rim |= bit(fresh);
        rim.push_back(fresh++);
      }
      rim.push_back(y);
      for (int k = 2; k <= m - 2; k++)
        deep_rim |= bit(rim[k]);
      if (m >= 3) {
        for (int k = 1; k < m; k++) {
          bool source = false;
          for (int h = 1; h < m - 1; h++)
            if (h != k && h + 1 != k)
              source = true;
          if (!source)
            unsuitable |= bit(rim[k]);
        }
      }
      for (int k = 0; k < m; k++)
        for (int pole : {p, q})
          triangles.push_back({pole, rim[k], rim[k + 1]});
    }
    universe = 0;
    incident_faces.assign(fresh, 0);
    vertex_masks.clear();
    map<Edge, vector<int>> incident;
    for (int i = 0; i < (int)triangles.size(); i++) {
      auto tri = triangles[i];
      vertex_masks.push_back(mask(tri));
      universe |= vertex_masks.back();
      for (int j = 0; j < 3; j++) {
        int a = tri[j], b = tri[(j + 1) % 3];
        incident_faces[a] |= bit(i);
        incident[{min(a, b), max(a, b)}].push_back(i);
      }
    }
    if (set<Mask>(vertex_masks.begin(), vertex_masks.end()).size() !=
        vertex_masks.size()) {
      invalid++;
      return true;
    }
    all_triangles = bit(vertex_masks.size()) - 1;
    adj.assign(vertex_masks.size(), 0);
    for (auto &[e, ports] : incident) {
      if (ports.size() != 2) {
        invalid++;
        return true;
      }
      int a = ports[0], b = ports[1];
      adj[a] |= bit(b);
      adj[b] |= bit(a);
    }
    eligible_apices = refined ? universe : (universe & ~unsuitable);
    for (Mask t = deep_rim & eligible_apices; t; t &= t - 1) {
      int v = lowest_index(t);
      if (trace(all_triangles & ~incident_faces[v])) {
        traceable.clear();
        return true;
      }
    }
    polygons();
    tested.clear();
    vector<int> avail;
    for (int i = 0; i < (int)patch.size(); i++)
      avail.push_back(i);
    bool ok = safe({}, avail);
    traceable.clear();
    return ok;
  }
  bool refine_lengths(int j) {
    if (j == (int)strips.size())
      return examine();
    if (!refine_lengths(j + 1))
      return false;
    if (len[j] < 3)
      return true;
    len[j] += 2;
    bool ok = refine_lengths(j + 1);
    len[j] -= 2;
    return ok;
  }
  bool expand(int j) {
    if (j == (int)strips.size()) {
      if (examine())
        return true;
      refined_profiles++;
      refined = true;
      bool ok = refine_lengths(0);
      refined = false;
      return ok;
    }
    for (len[j] = 1; len[j] <= 4; len[j]++)
      if (!expand(j + 1))
        return false;
    return true;
  }
};
int main() {
  int id, nf, ns, records = 0;
  bool all_passed = true;
  while (cin >> id >> nf >> ns) {
    records++;
    ConeTest t;
    t.id = id;
    t.f.resize(nf);
    t.strips.resize(ns);
    t.len.resize(ns);
    t.axes.resize(5);
    for (auto &f : t.f)
      for (int &v : f)
        cin >> v;
    for (auto &s : t.strips)
      for (int &v : s)
        cin >> v;
    for (auto &e : t.axes)
      for (int &v : e)
        cin >> v;
    if (!cin)
      throw runtime_error("truncated dense template");
    bool ok = t.expand(0);
    all_passed &= ok;
    cout << id << " " << ok << " " << t.cases << " " << t.searches << " "
         << t.invalid << " " << t.refined_profiles << endl;
  }
  if (!cin.eof() || records != 7 || !all_passed)
    return 1;
}
