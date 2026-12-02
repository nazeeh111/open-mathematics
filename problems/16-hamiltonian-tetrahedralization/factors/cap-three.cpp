#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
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
Mask bit(int i) { return Mask(1) << i; }
long long records = 0, checks = 0;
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
void examine(vector<Face> triangles, const vector<Strip> &strips,
             const vector<int> &counts, int marked) {
  vector<int> caps;
  int fresh = 0;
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
    for (int k = 1; k < counts[j]; k++)
      rim.push_back(fresh++);
    rim.push_back(y);
    for (int k = 0; k < counts[j]; k++)
      for (int pole : {p, q}) {
        if (marked == j && k <= 4 && counts[j] - 1 - k <= 4)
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
  for (int cap : caps) {
    checks++;
    int successes = 0;
    for (int v : apices) {
      Mask live = (bit(n) - 1) ^ at_vertex[v];
      int start = cap;
      if (at_vertex[v] & bit(cap)) {
        vector<int> opposite;
        for (int a : triangles[cap])
          if (a != v)
            opposite.push_back(a);
        const auto &on_edge = incident.at(edge(opposite[0], opposite[1]));
        start = on_edge[0] == cap ? on_edge[1] : on_edge[0];
      }
      if ((live & bit(start)) && has_path_from(adj, start, live ^ bit(start))) {
        if (++successes == 3)
          break;
      }
    }
    if (successes < 3) {
      cerr << "FAIL cap " << cap << " expansion ";
      for (int l : counts)
        cerr << l << ' ';
      cerr << " mark " << marked << " facets ";
      for (auto f : triangles)
        cerr << f[0] << ',' << f[1] << ',' << f[2] << ' ';
      cerr << '\n';
      exit(1);
    }
  }
}
void lengths(const vector<Face> &triangles, const vector<Strip> &strips,
             vector<int> &counts, int j, int mark) {
  if (j == (int)strips.size()) {
    examine(triangles, strips, counts, mark);
    return;
  }
  for (counts[j] = 2; counts[j] <= (j == mark ? 9 : 4); counts[j]++)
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
    if (!cin)
      throw runtime_error("truncated template record");
    for (int m = -1; m < ns; m++)
      lengths(f, s, l, 0, m);
    templates++;
  }
  if (!cin.eof() || templates != 368)
    throw runtime_error("incomplete template stream");
  cout << templates << " templates, " << records << " expanded graphs, "
       << checks << " caps passed at three distinct apices\n";
}
