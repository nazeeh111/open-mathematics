#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint64_t;
using Face = array<int, 3>;
using E = pair<int, int>;
U bit(int v) { return U(1) << v; }
E edge(int a, int b) { return minmax(a, b); }
bool finish(const vector<U> &A, int v, U left, int close) {
  if (!left)
    return close < 0 || bool(A[v] & bit(close));
  U avail = left | bit(v) | (close < 0 ? 0 : bit(close));
  int ends = 0;
  for (U s = left; s; s &= s - 1) {
    int l = countr_zero(s), d = popcount(A[l] & avail);
    if (!d || (d == 1 && (close >= 0 || ++ends > 1)))
      return false;
  }
  for (U s = left & A[v]; s; s &= s - 1) {
    int w = countr_zero(s);
    if (finish(A, w, left ^ bit(w), close))
      return true;
  }
  return false;
}
bool has_path(const vector<U> &A, U live) {
  for (U s = live; s; s &= s - 1) {
    int x = countr_zero(s);
    if (finish(A, x, live ^ bit(x), -1))
      return true;
  }
  return false;
}
vector<U> cell_graph(const vector<int> &out, const vector<Face> &T,
                     const vector<int> &l) {
  int n = T.size() + out.size() + accumulate(l.begin(), l.end(), 0);
  vector<U> A(n);
  map<E, vector<int>> sides;
  auto add = [&](int a, int b) {
    A[a] |= bit(b);
    A[b] |= bit(a);
  };
  for (int i = 0; i < T.size(); i++)
    for (int j = 0; j < 3; j++)
      sides[edge(T[i][j], T[i][(j + 1) % 3])].push_back(i);
  int k = T.size() + out.size();
  for (int i = 0; i < out.size(); i++) {
    int j = (i + 1) % out.size(), src = T.size() + i, prev = src;
    sides[edge(out[i], out[j])].push_back(src);
    for (int m = 0; m < l[i]; m++) {
      add(prev, k);
      prev = k++;
    }
    add(prev, T.size() + j);
  }
  for (auto [e, v] : sides) {
    if (v.size() != 2)
      throw runtime_error("plane-map edge does not have two sides");
    add(v[0], v[1]);
  }
  return A;
}
vector<int> ring, l;
vector<Face> tris;
vector<int> poles(14);
long long hard = 0, easy = 0, invalid = 0, cell = 0, small = 0;
void test() {
  int n = accumulate(l.begin(), l.end(), 0);
  if (n < 3) {
    ++small;
    return;
  }
  vector<Face> F;
  auto outer = [&](int x, int y) {
    if (poles[2 * x] == poles[2 * y] || poles[2 * x] == poles[2 * y + 1])
      return poles[2 * x + 1];
    if (poles[2 * x + 1] == poles[2 * y] ||
        poles[2 * x + 1] == poles[2 * y + 1])
      return poles[2 * x];
    throw runtime_error("adjacent axes have no common pole");
  };
  for (auto [a, b, c] : tris)
    F.push_back({outer(a, b), outer(b, c), outer(c, a)});
  int offset = 0;
  for (int i = 0; i < ring.size(); i++) {
    int x = ring[i], y = ring[(i + 1) % ring.size()];
    F.push_back({outer(x, y), outer(y, x), 8 + offset});
    for (int j = 0; j < l[i]; j++) {
      int next = (offset + 1) % n;
      for (int q = 0; q < 2; q++)
        F.push_back({poles[2 * y + q], 8 + offset, 8 + next});
      offset = next;
    }
  }
  int maxv = 8 + n;
  vector<int> first(maxv * maxv, -1);
  if (F.size() >= 64)
    throw runtime_error("facet graph exceeds mask width");
  vector<U> A(F.size());
  for (int i = 0; i < F.size(); i++)
    for (int j = 0; j < 3; j++) {
      auto [a, b] = edge(F[i][j], F[i][(j + 1) % 3]);
      int key = a * maxv + b;
      int prev = first[key];
      if (prev == -2) {
        ++invalid;
        return;
      }
      if (prev >= 0) {
        A[prev] |= bit(i);
        A[i] |= bit(prev);
        first[key] = -2;
      } else
        first[key] = i;
    }
  for (auto neigh : A)
    if (popcount(neigh) != 3) {
      ++invalid;
      return;
    }
  if (finish(A, 0, bit(A.size()) - 2, 0)) {
    easy++;
    return;
  }
  {
    cout << "no HC map " << hard << " lengths ";
    for (auto a : l)
      cout << a;
    cout << '\n' << flush;
    throw runtime_error("unresolved boundary");
  }
}
void recurse(int i, int mask) {
  if (i == l.size()) {
    test();
    return;
  }
  if (mask & (1 << i)) {
    for (int k : {1, 2}) {
      l[i] = k;
      recurse(i + 1, mask);
    }
  } else {
    l[i] = 0;
    recurse(i + 1, mask);
  }
}
int main() {
  int m, h;
  while (cin >> m >> h) {
    ring.resize(m);
    tris.resize(h);
    for (int &x : ring)
      cin >> x;
    for (auto &t : tris)
      for (int &x : t)
        cin >> x;
    for (int &x : poles)
      cin >> x;
    if (!cin)
      throw runtime_error("truncated pole assignment");
    l.assign(m, 0);
    for (int mask = 0; mask < (1 << m); mask++) {
      for (int i = 0; i < m; i++)
        l[i] = (mask >> i) & 1;
      auto A = cell_graph(ring, tris, l);
      if (has_path(A, bit(A.size()) - 1)) {
        ++cell;
        continue;
      }
      recurse(0, mask);
    }
    ++hard;
  }
  if (!cin.eof() || hard != 206 || small)
    throw runtime_error("incomplete coverage");
  cout << hard << " pole assignments; " << cell << " cell path masks; " << easy
       << " boundary cycles; " << invalid << " nonsimplicial patterns.\n";
}
