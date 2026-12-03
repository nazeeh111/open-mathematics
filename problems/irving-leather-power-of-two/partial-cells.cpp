// Single opposite marked-pair relaxations. This includes the published market
// routines but supplies a small full-coordinate evaluator of its own.
#define main previous_main
#include "sparse-budget.cpp"
#undef main
#include <set>

using Matrix = std::array<int, 8>;
using Models = std::set<Matrix>;

Models possibilities(int target, int lambda, const Matrix &base) {
  int unit1 = __builtin_ctz((unsigned)pairs[target]);
  int unit2 = __builtin_ctz((unsigned)(pairs[target] & (pairs[target] - 1)));
  std::array<std::vector<int>, 4> holders;
  for (int j = 0; j < 8; ++j) {
    int own = j / 2;
    int extra = causes[j] & ~(1 << own);
    int origin = extra ? __builtin_ctz((unsigned)extra) : own;
    holders[origin].push_back(j);
  }
  Models out;
  for (int first = 0; first < 2; ++first)
    for (int second = 0; second < 2; ++second) {
      int real[8]{};
      bool coherent = true;
      for (auto [unit, swap] :
           {std::pair<int, int>{unit1, first}, {unit2, second}}) {
        if (holders[unit].size() != 2)
          std::abort();
        for (int k = 0; k < 2; ++k) {
          int j = holders[unit][k];
          real[j] = 2 * unit + (k ^ swap);
          if (causes[j] == (1 << (j / 2)) && real[j] != j)
            coherent = false;
        }
      }
      if (!coherent)
        continue;
      for (int parity = 0; parity < 2; ++parity)
        for (int whole = 0; whole < (lambda == 4 ? 2 : 1); ++whole) {
          Matrix next = base;
          bool compatible = true;
          for (int direction = 0; direction < 2; ++direction) {
            int row_unit = direction ? unit2 : unit1,
                col_unit = direction ? unit1 : unit2;
            for (int m = 2 * row_unit; m < 2 * row_unit + 2; ++m)
              for (int j : holders[col_unit]) {
                bool unavailable = (lambda == 4 && direction == whole) ||
                                   ((m ^ real[j]) & 1) == parity;
                if (!unavailable)
                  continue;
                // In this particular two-unit bin all previous cross edges
                // are visible in base; a collision makes the histories
                // incompatible.
                if (!(base[m] & (1 << j)))
                  compatible = false;
                next[m] &= ~(1 << j);
              }
          }
          if (compatible)
            out.insert(next);
        }
    }
  return out;
}

void full_score(int range, std::vector<int> &maxima,
                const std::vector<int> &q3) {
  fresh_permutations[0] = 1;
  domains[0] = 0;
  for (int s = 1; s < 256; ++s) {
    int bit = s & -s, i = __builtin_ctz((unsigned)bit);
    domains[s] = domains[s ^ bit] | causes[i];
    fresh_permutations[s] = permanent(s, s);
    single_cycle[s] = cycle_path(s ^ bit, i, i);
  }
  completion_bounds(15);
  int q2 = std::accumulate(pair_count, pair_count + 6, 0);
  // Evaluate a single common first move for all prefix ideals. The maximum
  // over moves is taken before maximizing over opposite-side mask models.
  std::vector<int> first(range + 1, ideals.size());
  for (int x = 1; x < 256; ++x)
    if (single_cycle[x] && card(domains[x]) >= 3 && card(x) <= range) {
      int step = card(x);
      std::vector<int> scores(range + 1);
      for (auto [live, unused] : ideals) {
        bool include = (x & ~live) == 0;
        int perm_by_size[9]{};
        if (include) {
          int rem = live ^ x;
          for (int q = rem;; q = (q - 1) & rem) {
            perm_by_size[card(x | q)] += fresh_permutations[x | q];
            if (!q)
              break;
          }
          for (int i = 1; i <= 8; ++i)
            perm_by_size[i] += perm_by_size[i - 1];
        }
        for (int c = step; c <= range; ++c) {
          scores[c] += completion_cap[c - step][live & ~x];
          if (include)
            scores[c] += std::min(perm_by_size[std::min(c, 8)],
                                  market_cap[card(live)][c - step]);
        }
      }
      for (int c = step; c <= range; ++c)
        first[c] = std::max(first[c], scores[c]);
    }
  for (int c = 0; c <= range; ++c) {
    int h = 0;
    for (auto [live, s] : ideals)
      h += completion_cap[c][live];
    h = std::min({h, first[c], market_cap[8][prefix_cost + c]});
    int score = h - 1 + 3 * q2 + std::min(q3[c], h - 1 - q2);
    if (q3[c] >= 0)
      maxima[c] = std::max(maxima[c], score);
  }
}

int rich[2][7][7][7];
void load_rich(int scale, const char *path) {
  std::ifstream f(path);
  if (!f)
    std::abort();
  int row[16];
  while (f >> row[0]) {
    for (int j = 1; j < 16; ++j)
      if (!(f >> row[j]))
        std::abort();
    for (int a = 0; a < row[3]; ++a)
      for (int b = 0; b < row[5]; ++b)
        for (int c = 0; c < row[6]; ++c) {
          rich[scale][a][b][c] = std::max(rich[scale][a][b][c], row[7]);
          rich[scale][a][c][b] = std::max(rich[scale][a][c][b], row[7]);
        }
  }
}
struct TripleOption {
  int men, cost, value;
};
using Options = std::array<std::vector<TripleOption>, 4>;
Options ordinary_options(int range) {
  Options opts;
  int ix = 0;
  for (int T : {7, 11, 13, 14}) {
    completion_bounds(T);
    int inside[3]{}, k = 0, sub = 0, charged = 0;
    for (int j = 0; j < 6; ++j)
      if (!(pairs[j] & ~T)) {
        inside[k++] = pair_count[j];
        sub += pair_count[j];
      }
    for (int i = 0; i < 8; ++i)
      if (card(causes[i]) == 2 && !(causes[i] & ~T))
        charged += 7 - card(fresh_women[i]) - (causes[i] == causes[i ^ 1]);
    for (int act = 0; act < 256; ++act)
      if (!act || domains[act] == T) {
        int best = -1;
        for (int c = card(act);
             c <= std::min(range, card(act) * (card(act) - 1)); ++c) {
          int val = 0;
          for (auto [live, u] : ideals)
            if (!(u & ~T))
              val += completion_cap[c][live & act];
          val = std::min({val, triple_cap,
                          conditional_triple[inside[0]][inside[1]][inside[2]],
                          cost_triple[std::min(24, charged + c)][inside[0]]
                                     [inside[1]][inside[2]]}) -
                1 - sub;
          if (val > best) {
            opts[ix].push_back({act, c, val});
            best = val;
          }
        }
      }
    ++ix;
  }
  return opts;
}
std::vector<int> conditioned_triples(const Options &opts, int target,
                                     int lambda, int range) {
  using Table = std::array<std::array<int, 49>, 256>;
  Table old{}, next{};
  std::vector<std::pair<int, int>> current{{0, 0}}, added;
  for (auto &row : old)
    row.fill(-1);
  old[0][0] = 0;
  int ix = 0;
  for (int T : {7, 11, 13, 14}) {
    int cap = 1000;
    if (!(pairs[target] & ~T)) {
      int two[2]{}, k = 0;
      for (int j = 0; j < 6; ++j)
        if (j != target && !(pairs[j] & ~T))
          two[k++] = pair_count[j];
      cap = rich[lambda - 3][pair_count[target]][two[0]][two[1]] - 1 -
            pair_count[target] - two[0] - two[1];
    }
    for (auto &row : next)
      row.fill(-1);
    added.clear();
    for (auto [men, c] : current)
      for (auto opt : opts[ix]) {
        if ((men & opt.men) || c + opt.cost > range || cap < 0)
          continue;
        int m = men | opt.men, b = c + opt.cost;
        if (next[m][b] < 0)
          added.emplace_back(m, b);
        next[m][b] =
            std::max(next[m][b], old[men][c] + std::min(cap, opt.value));
      }
    current.swap(added);
    old.swap(next);
    ++ix;
  }
  std::vector<int> values(range + 1, -1);
  for (auto [men, c] : current)
    values[c] = std::max(values[c], old[men][c]);
  for (int c = 1; c <= range; ++c)
    values[c] = std::max(values[c], values[c - 1]);
  return values;
}
int main(int argc, char **argv) {
  if (argc != 7)
    return 2;
  triple_cap = std::atoi(argv[2]);
  set_triple_caps(argv[3]);
  set_cost_caps(argv[4]);
  load_rich(0, argv[5]);
  load_rich(1, argv[6]);
  int limit = std::atoi(argv[1]);
  for (auto &row : market_cap)
    for (int &x : row)
      std::cin >> x;
  while (std::cin >> prefix_cost) {
    for (int &x : pair_count)
      std::cin >> x;
    for (int &x : causes)
      std::cin >> x;
    Matrix base;
    for (int &x : base)
      std::cin >> x;
    std::cin >> ideal_count;
    ideals.clear();
    while (ideal_count--) {
      int live, s;
      std::cin >> live >> s;
      ideals.emplace_back(live, s);
    }
    int range = limit - prefix_cost;

    std::copy(base.begin(), base.end(), fresh_women);
    fresh_permutations[0] = 1;
    domains[0] = 0;
    for (int m = 1; m < 256; ++m) {
      int lo = m & -m, i = __builtin_ctz((unsigned)lo);
      domains[m] = domains[m ^ lo] | causes[i];
      fresh_permutations[m] = permanent(m, m);
      single_cycle[m] = cycle_path(m ^ lo, i, i);
    }
    auto options = ordinary_options(range);
    for (int target = 0; target < 6; ++target)
      for (int lambda : {3, 4}) {
        if (pair_count[target] > 0 &&
            (lambda == 4 ||
             (pair_count[target] != 1 && pair_count[target] != 3)))
          continue;
        std::vector<int> best(range + 1, -1);
        auto local_q = conditioned_triples(options, target, lambda, range);

        for (auto const &fresh : possibilities(target, lambda, base)) {
          std::copy(fresh.begin(), fresh.end(), fresh_women);
          full_score(range, best, local_q);
        }
        std::cout << target << ' ' << lambda;
        for (auto v : best)
          std::cout << ' ' << v;
        std::cout << '\n';
      }
    std::cout << "E\n";
  }
}
