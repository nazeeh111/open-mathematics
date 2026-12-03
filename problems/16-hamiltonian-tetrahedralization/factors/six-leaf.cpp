#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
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
  vector<Face> f, triangles;
  vector<Edge> axes;
  vector<Strip> strips;
  vector<int> len;
  int id, marked, pos, all_exact, upper;
  long long cases = 0, searches = 0, invalid = 0, refined_profiles = 0;
  vector<Mask> adj, incident_faces, vertex_masks, cofacial;
  Mask universe, eligible_apices, rank_apices, private_rim, deep_rim,
      all_triangles, ports;
  vector<Patch> patch;
  map<array<Mask, 3>, bool> traceable;
  map<Edge, vector<int>> byedge;
  set<vector<int>> tested;
  struct Gap {
    int strip, first, count;
    bool grows;
  };
  vector<Gap> gaps;
  vector<int> phantom;
  vector<Mask> failed_patches;
  array<int, 2> caps;
  bool path(int head, Mask left, vector<int> &witness) {
    if (!left) {
      witness.push_back(head);
      return true;
    }
    Mask available = left | bit(head), next = adj[head] & left;
    if (!next)
      return false;
    if (!(next & (next - 1))) {
      int x = lowest_index(next);
      if (!path(x, left ^ bit(x), witness))
        return false;
      witness.push_back(head);
      return true;
    }
    int ends = 0;
    for (Mask s = left; s; s &= s - 1) {
      int x = lowest_index(s);
      Mask choices = adj[x] & available;
      if (!choices)
        return false;
      if (!(choices & (choices - 1))) {
        if (choices == bit(head) || ++ends > 1)
          return false;
      }
    }
    // Removing the old head must leave a connected residual path.
    Mask seen = left & -left, queue = seen;
    while (queue) {
      int x = lowest_index(queue);
      queue ^= bit(x);
      Mask more = adj[x] & left & ~seen;
      seen |= more;
      queue |= more;
    }
    if (seen != left)
      return false;
    for (Mask s = next; s; s &= s - 1) {
      int x = lowest_index(s);
      if (path(x, left ^ bit(x), witness)) {
        witness.push_back(head);
        return true;
      }
    }
    return false;
  }
  bool trace(int v, Mask live) {
    array<int, 2> own = caps;
    for (int j = 0; j < 2; j++)
      if (vertex_masks[caps[j]] & bit(v)) {
        Edge e{};
        int count = 0;
        for (int x : triangles[caps[j]])
          if (x != v)
            e[count++] = x;
        sort(e.begin(), e.end());
        const auto &out = byedge.at(e);
        own[j] = out[0] == caps[j] ? out[1] : out[0];
      }
    int a = own[0], b = own[1];
    if (!((live & bit(a)) && (live & bit(b))))
      return false;
    int extra = triangles.size();
    bool retain = a == b;
    if (retain && v != strips[marked][1] && v != strips[marked][2])
      return false;
    array<Mask, 3> key = {live, retain ? 0 : bit(min(a, b)),
                          retain ? 0 : bit(max(a, b))};
    auto it = traceable.find(key);
    if (it != traceable.end())
      return it->second;
    if (!retain) {
      adj[extra] = bit(a) | bit(b);
      adj[a] |= bit(extra);
      adj[b] |= bit(extra);
      live |= bit(extra);
    }
    Mask starts = live, forced = 0;
    for (Mask s = live; s; s &= s - 1) {
      int x = lowest_index(s);
      if (population(adj[x] & live) <= 1)
        forced |= bit(x);
    }
    bool ok = false;
    vector<int> witness;
    if (population(forced) <= 2) {
      if (forced)
        starts = forced & -forced;
      if (!retain && (starts & bit(extra))) {
        ok = path(extra, live ^ bit(extra), witness);
        starts ^= bit(extra);
      }
      for (Mask s = starts; !ok && s; s &= s - 1) {
        int x = lowest_index(s);
        ok = path(x, live ^ bit(x), witness);
      }
    }
    if (ok) {
      Mask checked = 0;
      for (size_t i = 0; i < witness.size(); i++) {
        int x = witness[i];
        if ((checked & bit(x)) || (i && !(adj[witness[i - 1]] & bit(x))))
          throw runtime_error("invalid path certificate");
        checked |= bit(x);
      }
      if (checked != live)
        throw runtime_error("incomplete path certificate");
    }
    if (!retain) {
      adj[a] ^= bit(extra);
      adj[b] ^= bit(extra);
      adj[extra] = 0;
    }
    traceable[key] = ok;
    return ok;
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
      if (population(z) > 1 && !(z & ports)) {
        Mask induced = 0;
        for (int i = 0; i < (int)vertex_masks.size(); i++)
          if ((vertex_masks[i] & nodes) == vertex_masks[i])
            induced |= bit(i);
        // A coarse one-column gap can put three old patch corners
        // together in an artificial triangle. Each such middle triangle
        // requires both neighboring triangles of its row in the true patch.
        Mask excess = induced & ~z;
        for (int middle : phantom)
          if ((z & bit(middle - 2)) && (z & bit(middle + 2)))
            excess &= ~bit(middle);
        if (!excess)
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
    for (Mask s = rank_apices; s; s &= s - 1) {
      int v = lowest_index(s);
      Mask linked = cofacial[v];
      for (int j : chosen)
        if (patch[j].vertex_masks & bit(v))
          linked |= patch[j].vertex_masks;
      if (population(universe & ~linked) <= 4)
        return true;
    }

    vector<int> best;
    bool cone = false;
    for (Mask s = eligible_apices; s; s &= s - 1) {
      int v = lowest_index(s);
      Mask live = all_triangles & ~incident_faces[v];
      for (int j : chosen)
        if (patch[j].vertex_masks & bit(v))
          live &= ~patch[j].faces;
      if (!trace(v, live))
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
      failed_patches.clear();
      for (int j : chosen)
        failed_patches.push_back(patch[j].vertex_masks);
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
    triangles.clear();
    Mask obsolete = 0;
    for (auto s : strips)
      obsolete |= bit(s[0]);
    for (auto t : f)
      if (!(mask(t) & obsolete))
        triangles.push_back(t);
    private_rim = deep_rim = 0;
    Mask unsuitable = 0;
    Mask rank_allowed = ~Mask{0};
    phantom.clear();
    for (int j = 0; j < (int)strips.size(); j++) {
      auto [c, p, q, x, y] = strips[j];
      int m = len[j];
      vector<int> rim{x};
      for (int k = 1; k < m; k++) {
        private_rim |= bit(fresh);
        rim.push_back(fresh++);
      }
      rim.push_back(y);
      for (int k = 2; k <= m - 2; k++)
        deep_rim |= bit(rim[k]);
      int rowstart = triangles.size();
      for (const auto &gap : gaps)
        if (gap.strip == j && gap.grows) {
          rank_allowed &= bit(p) | bit(q);
          for (int h = 0; h <= m; h++) {
            bool source = false;
            for (int k = gap.first; k < gap.first + gap.count; k++)
              if (k != h && k + 1 != h)
                source = true;
            if (!source)
              unsuitable |= bit(rim[h]);
          }
          if (gap.count == 1) {
            int middle = rowstart + 2 * gap.first;
            phantom.push_back(middle);
            phantom.push_back(middle + 1);
          }
        }
      for (int k = 0; k < m; k++) {
        if (j == marked && k == pos) {
          int first = triangles.size();
          caps = {first, first + 1};
        }
        for (int pole : {p, q})
          triangles.push_back({pole, rim[k], rim[k + 1]});
      }
    }
    ports = bit(caps[0]) | bit(caps[1]);
    universe = 0;
    incident_faces.assign(fresh, 0);
    vertex_masks.clear();
    byedge.clear();
    auto &incident = byedge;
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
    adj.assign(vertex_masks.size() + 1, 0);
    for (auto &[e, ports] : incident) {
      if (ports.size() != 2) {
        invalid++;
        return true;
      }
      int a = ports[0], b = ports[1];
      adj[a] |= bit(b);
      adj[b] |= bit(a);
    }
    rank_apices = universe & rank_allowed;
    eligible_apices = universe & ~unsuitable;
    cofacial.assign(fresh, 0);
    for (auto face : vertex_masks)
      for (Mask v = face; v; v &= v - 1)
        cofacial[lowest_index(v)] |= face;
    for (Mask s = rank_apices; s; s &= s - 1)
      if (population(universe & ~cofacial[lowest_index(s)]) <= 4)
        return true;
    for (Mask s = deep_rim & eligible_apices; s; s &= s - 1) {
      int v = lowest_index(s);
      if (trace(v, all_triangles & ~incident_faces[v])) {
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
  bool profile(int markpos) {
    pos = markpos;
    gaps.clear();
    for (int j = 0; j < (int)strips.size(); j++) {
      set<int> protected_cols = {0, len[j] - 1};
      if (j == marked)
        protected_cols.insert(pos);
      int previous = -1;
      for (int stop : protected_cols) {
        int n = stop - previous - 1;
        if (n > 0)
          gaps.push_back({j, previous + 1, n, !all_exact});
        previous = stop;
      }
    }
    if (examine())
      return true;
    if (!all_exact) {
      refined_profiles++;
      auto original_len = len;
      auto original_gaps = gaps;
      int original_pos = pos;
      int n = gaps.size();
      for (int choice = 0; choice < (1 << n); choice++) {
        len = original_len;
        gaps = original_gaps;
        pos = original_pos;
        vector<int> offset(len.size());
        for (int j = 0; j < n; j++) {
          auto &gap = gaps[j];
          int strip = gap.strip;
          bool grow = choice & (1 << j);
          if (grow && strip == marked && gap.first < original_pos)
            pos += 2;
          gap.first += offset[strip];
          gap.grows = grow;
          if (grow) {
            gap.count += 2;
            len[strip] += 2;
            offset[strip] += 2;
          }
        }
        if (!examine())
          goto fail;
      }
      len = original_len;
      gaps = original_gaps;
      pos = original_pos;
      return true;
    }
  fail:
    cerr << "uncovered id " << id << " mark " << marked << " position " << pos
         << " lengths";
    for (int l : len)
      cerr << " " << l;
    cerr << " chosen facet vertex sets";
    for (Mask vertices : failed_patches) {
      cerr << " {";
      for (Mask t = vertices; t; t &= t - 1)
        cerr << " " << lowest_index(t);
      cerr << " }";
    }
    cerr << endl;
    return false;
  }
  bool expand(int j) {
    if (j == (int)len.size()) {
      for (int h = 0; h < len[marked]; h++)
        if ((all_exact || (h <= 3 && len[marked] - 1 - h <= 3)) && !profile(h))
          return false;
      return true;
    }
    int mx = all_exact ? upper : (j == marked ? 7 : 4);
    for (len[j] = 1; len[j] <= mx; len[j]++)
      if (!expand(j + 1))
        return false;
    return true;
  }
};
int main(int argc, char **argv) {
  if (argc != 4) {
    cerr << "usage: checker exact-max-length-or-0 record-number-or-0 "
            "arm-index-or--1"
         << endl;
    return 2;
  }
  int mx = stoi(argv[1]), target = stoi(argv[2]), arm = stoi(argv[3]);
  if (mx < 0 || target < 0 || target > 7 || arm < -1 || arm > 5)
    return 2;
  int id, nf, ns, records = 0, checked_arms = 0;
  bool okay = true;
  while (cin >> id >> nf >> ns) {
    ConeTest t;
    t.id = id;
    t.f.resize(nf);
    t.strips.resize(ns);
    t.len.resize(ns);
    t.axes.resize(5);
    t.all_exact = mx != 0;
    t.upper = mx;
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
      throw runtime_error("truncated input");
    records++;
    if (target && target != records)
      continue;
    for (int h = 0; h < ns; h++)
      if (arm < 0 || arm == h) {
        checked_arms++;
        t.marked = h;
        t.cases = t.invalid = t.searches = t.refined_profiles = 0;
        bool success = t.expand(0);
        cout << "record " << records << " id " << id << " arm " << h << " "
             << success << " " << t.cases << " " << t.searches << " "
             << t.invalid << " " << t.refined_profiles << endl;
        okay &= success;
      }
  }
  return cin.eof() && records == 7 && checked_arms && okay ? 0 : 1;
}
