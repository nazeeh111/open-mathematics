// Compute outward contributions of each two-unit prefix, at all residual
// budgets.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;
int card(int m) { return __builtin_popcount((unsigned)m); }
const int pairs[] = {3, 5, 9, 6, 10, 12};
int triple_cap=38;
bool condition_full=false;
int conditional_triple[7][7][7];
int cost_triple[25][7][7][7];
void set_cost_caps(const char *path) {
  std::ifstream input(path);
  if(!input) std::abort();
  int c, row[16];
  bool seen[25]{};
  while(input >> c) {
    if(c<0 || c>24) std::abort();
    for(int &v:row) if(!(input>>v)) std::abort();
    for(int i=0;i<row[3];++i) for(int j=0;j<row[5];++j) for(int k=0;k<row[6];++k) {
      if(i>6 || j>6 || k>6) std::abort();
      cost_triple[c][i][j][k]=std::max(cost_triple[c][i][j][k],row[7]);
    }
    seen[c]=true;
  }
  for(bool present:seen) if(!present) std::abort();
}
void set_triple_caps(const char *path) {
  std::ifstream input(path);
  if (!input) std::abort();
  int row[16], read = 0;
  while (input >> row[0]) {
    for (int i=1;i<16;++i) if (!(input >> row[i])) std::abort();
    int limits[]={row[3]-1,row[5]-1,row[6]-1};
    if (std::any_of(limits,limits+3,[](int x){return x<0 || x>6;})) std::abort();
    for(int i=0;i<=limits[0];++i)
      for(int j=0;j<=limits[1];++j)
        for(int k=0;k<=limits[2];++k)
          conditional_triple[i][j][k]=std::max(conditional_triple[i][j][k],row[7]);
    ++read;
  }
  if(!read) std::abort();
}
int market_cap[9][49], pair_count[6], causes[8], fresh_women[8], domains[256],
    prefix_cost, ideal_count;
int fresh_permutations[256], single_cycle[256], completion_cap[49][256],
    next_state[256][49], triple_value[256][49], one_triple[256][49];
vector<pair<int, int>> ideals;
int permanent(int m, int women) {
  if (!m)
    return 1;
  int i = __builtin_ctz((unsigned)m), alt = women & fresh_women[i], out = 0;
  while (alt) {
    int u = alt & -alt;
    alt -= u;
    out += permanent(m ^ (1 << i), women ^ u);
  }
  return out;
}
bool cycle_path(int available, int last, int initial) {
  if (!available)
    return fresh_women[last] >> initial & 1;
  int choice = fresh_women[last] & available;
  while (choice) {
    int bit = choice & -choice;
    choice -= bit;
    if (cycle_path(available ^ bit, __builtin_ctz((unsigned)bit), initial))
      return true;
  }
  return false;
}
void completion_bounds(int T) {
  int free = 0;
  for (int i = 0; i < 8; ++i)
    if ((causes[i] & ~T) == 0)
      free |= 1 << i;
  int possible[256]{};
  for (int m = 1; m < 256; ++m)
    if (!(m & ~free))
      possible[m] = (single_cycle[m] &&
                     (T == 15 ? card(domains[m]) >= 3 : domains[m] == T));
  for (int b = 1; b < 256; b *= 2)
    for (int m = 0; m < 256; ++m)
      if (m & b)
        possible[m] |= possible[m ^ b];
  possible[0] = 1; // The empty continuation is always a candidate.
  for (int c = 0; c <= 48 - prefix_cost; ++c) {
    for (int m = 0; m < 256; ++m)
      completion_cap[c][m] = (!(m & ~free) && card(m) <= c && possible[m])
                                 ? fresh_permutations[m]
                                 : 0;
    for (int b = 1; b < 256; b *= 2)
      for (int m = 0; m < 256; ++m)
        if (m & b)
          completion_cap[c][m] += completion_cap[c][m ^ b];
    for (int m = 0; m < 256; ++m)
      completion_cap[c][m] = min(completion_cap[c][m], market_cap[card(m)][c]);
  }
}
void evaluate_prefix() {
  int pair_total = accumulate(pair_count, pair_count + 6, 0),
      budget_limit = 48 - prefix_cost;
  domains[0] = 0;
  fresh_permutations[0] = 1;
  for (int m = 1; m < 256; ++m) {
    int lo = m & -m, i = __builtin_ctz((unsigned)lo);
    domains[m] = domains[m ^ lo] | causes[i];
    fresh_permutations[m] = permanent(m, m);
    single_cycle[m] = cycle_path(m ^ lo, i, i);
  }
  // The first suffix event must have causal support on at least three marked
  // pairs.
  completion_bounds(15);
  int full_count[49]{};
  for (int r = 0; r <= budget_limit; ++r) {
    for (auto [live, s] : ideals)
      full_count[r] += completion_cap[r][live];
    full_count[r] = min(full_count[r], market_cap[8][prefix_cost + r]);
  }
  if (condition_full) {
    // All prefix ideals see one and the same first suffix rotation.
    // An included first move forces its whole support to change partner.
    int conditioned[49]{};
    std::fill(conditioned,conditioned+budget_limit+1,static_cast<int>(ideals.size()));
    for (int x=1;x<256;++x) {
      int step_cost=card(x);
      if(!single_cycle[x] || card(domains[x])<3 || step_cost>budget_limit) continue;
      int score[49]{};
      for (auto [live, unused_support] : ideals) {
        int terminal[9]{};
        bool allow=(x&~live)==0;
        if (allow) {
          int other=live^x;
          for(int q=other;;q=(q-1)&other) {
            terminal[card(x|q)]+=fresh_permutations[x|q];
            if(!q) break;
          }
          for(int k=1;k<=8;++k) terminal[k]+=terminal[k-1];
        }
        for(int c=step_cost;c<=budget_limit;++c) {
          score[c]+=completion_cap[c-step_cost][live&~x];
          if(allow) score[c]+=std::min(terminal[std::min(c,8)],
                                       market_cap[card(live)][c-step_cost]);
        }
      }
      for(int c=step_cost;c<=budget_limit;++c)
        conditioned[c]=std::max(conditioned[c],score[c]);
    }
    for(int c=0;c<=budget_limit;++c)
      full_count[c]=std::min(full_count[c],conditioned[c]);
  }
  // Maximize triple contributions with disjoint participants and additive
  // costs.
  memset(triple_value, -1, sizeof triple_value);
  triple_value[0][0] = 0;
  for (int T : {7, 11, 13, 14}) {
    completion_bounds(T);
    int pairs_inside = 0;
    std::vector<int> internal_pairs;
    for(int p=0;p<6;++p) if(!(pairs[p]&~T)) internal_pairs.push_back(pair_count[p]);
    int x=internal_pairs[0], y=internal_pairs[1], z=internal_pairs[2];
    int local_cap=std::min(triple_cap,conditional_triple[x][y][z]);
    int local_prefix=0;
    for(int i=0;i<8;++i)
      if(card(causes[i])==2 && (causes[i]&~T)==0)
        local_prefix += 7-card(fresh_women[i])-(causes[i]==causes[i^1]);
    for (int i = 0; i < 6; ++i)
      if (!(pairs[i] & ~T))
        pairs_inside += pair_count[i];
    memset(one_triple, -1, sizeof one_triple);
    for (int active = 0; active < 256; ++active)
      if (!active || domains[active] == T) {
        for (int c = card(active);
             c <= min(budget_limit, card(active) * (card(active) - 1)); ++c) {
          int val = 0;
          for (auto [live, s] : ideals)
            if (!(s & ~T))
              val += completion_cap[c][live & active];
          one_triple[active][c] = min({local_cap, val, cost_triple[min(24,local_prefix+c)][x][y][z]}) - 1 - pairs_inside;
        }
      }
    memset(next_state, -1, sizeof next_state);
    for (int used = 0; used < 256; ++used)
      for (int spent = 0; spent <= budget_limit; ++spent)
        if (triple_value[used][spent] >= 0) {
          int free = 255 ^ used;
          for (int active = free;; active = (active - 1) & free) {
            for (int c = card(active);
                 c <=
                 min(budget_limit - spent, card(active) * (card(active) - 1));
                 ++c)
              if (one_triple[active][c] >= 0)
                next_state[used | active][spent + c] =
                    max(next_state[used | active][spent + c],
                        triple_value[used][spent] + one_triple[active][c]);
            if (!active)
              break;
          }
        }
    memcpy(triple_value, next_state, sizeof triple_value);
  }
  for (int c = 0; c <= budget_limit; ++c) {
    int triple_total = 0;
    for (int m = 0; m < 256; ++m)
      for (int s = 0; s <= c; ++s)
        triple_total = max(triple_total, triple_value[m][s]);
    triple_total = min(triple_total, full_count[c] - 1 - pair_total);
    cout << ' ' << full_count[c] - 1 + 3 * pair_total + triple_total;
  }
  cout << '\n';
}
int main(int argc,char **argv) {
  if(argc>=2) triple_cap=std::atoi(argv[1]);
  if(triple_cap<1 || triple_cap>38 || argc>5) return 2;
  if(argc>=3) set_triple_caps(argv[2]);
  else for(auto &a:conditional_triple) for(auto &b:a) for(int &x:b) x=38;
  if(argc>=4 && std::string(argv[3])!="-") set_cost_caps(argv[3]);
  else for(auto &u:cost_triple) for(auto &a:u) for(auto &b:a) for(int &v:b) v=38;
  condition_full=argc==5 && std::string(argv[4])=="first";
  for (auto &row : market_cap)
    for (int &x : row)
      cin >> x;
  while (cin >> prefix_cost) {
    for (int &x : pair_count)
      cin >> x;
    for (int &x : causes)
      cin >> x;
    for (int &x : fresh_women)
      cin >> x;
    cin >> ideal_count;
    ideals.clear();
    while (ideal_count--) {
      int l, s;
      cin >> l >> s;
      ideals.emplace_back(l, s);
    }
    evaluate_prefix();
  }
}
