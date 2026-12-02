// Print undominated boundary tables for one restricted component.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

#include "cut-suffix.hpp"

using Table = std::array<int, 16>;
struct Move {
  std::vector<int> cycle;
  int men, units;
};
struct Ideal {
  unsigned steps;
  int units;
};

class Enumeration {
  int n, pairs, used_limit, opposite_coefficient;
  bool proper_only;
  SuffixBound suffix;
  std::vector<Move> moves;
  std::vector<int> history;
  std::vector<Table> frontier;
  std::uint64_t nodes = 0;

  static bool dominates(const Table &a, const Table &b) {
    for (int i = 0; i < 16; ++i)
      if (a[i] < b[i])
        return false;
    return true;
  }

  void save(const std::vector<Ideal> &ideals, int completion_bound) {
    Table table{};
    for (auto ideal : ideals)
      ++table[ideal.units];
    for (int bit = 1; bit <= 8; bit *= 2)
      for (int t = 0; t < 16; ++t)
        if (t & bit)
          table[t] += table[t ^ bit];
    if (proper_only) {
      int full = (1 << (n - pairs)) - 1;
      for (int t = 0; t < 16; ++t)
        if ((t & full) == full)
          table[t] = completion_bound;
    }
    for (const auto &old : frontier)
      if (dominates(old, table))
        return;
    frontier.erase(
        std::remove_if(frontier.begin(), frontier.end(),
                       [&](const Table &old) { return dominates(table, old); }),
        frontier.end());
    frontier.push_back(table);
  }

  int bound_completions(const std::array<int, 6> &who, std::uint64_t used,
                        const std::vector<Ideal> &ideals,
                        const std::array<int, 6> &causal) {
    std::uint64_t relative = 0;
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j)
        if (used & (std::uint64_t{1} << (n * i + who[j])))
          relative |= std::uint64_t{1} << (n * i + j);
    std::array<unsigned char, 64> weights{};
    for (auto ideal : ideals) {
      int live = (1 << n) - 1;
      for (size_t j = 0; j < history.size(); ++j)
        if (!(ideal.steps & (1U << j)))
          live &= ~moves[history[j]].men;
      ++weights[live];
    }
    std::array<unsigned char, 6> required{};
    for (int i = 0; i < n; ++i)
      required[i] = causal[i] | (1 << (i < 2 * pairs ? i / 2 : i - pairs));
    return suffix.compute(relative, weights, required);
  }

  void visit(const std::array<int, 6> &who, std::uint64_t used,
             const std::vector<Ideal> &ideals,
             const std::array<int, 6> &causal) {
    ++nodes;
    bool terminal = true;
    for (int k = 0; k < static_cast<int>(moves.size()); ++k) {
      const Move &move = moves[k];
      std::uint64_t newly = 0;
      auto next = who;
      int previous = move.cycle.back();
      for (int i : move.cycle) {
        next[previous] = who[i];
        newly |= std::uint64_t{1} << (n * previous + who[i]);
        previous = i;
      }
      if ((used & newly) || __builtin_popcountll(used | newly) > used_limit)
        continue;
      // Keep the lexicographically least ordering of independent exchanges.
      bool canonical = true;
      for (auto it = history.rbegin(); it != history.rend(); ++it) {
        if (moves[*it].men & move.men)
          break;
        if (*it > k) {
          canonical = false;
          break;
        }
      }
      if (!canonical)
        continue;
      int required_units = move.units;
      for (int i : move.cycle)
        required_units |= causal[i];
      if (proper_only && required_units == (1 << (n - pairs)) - 1)
        continue;
      auto next_causal = causal;
      for (int i : move.cycle)
        next_causal[i] = required_units;
      terminal = false;
      unsigned required = 0;
      for (size_t j = 0; j < history.size(); ++j)
        if (moves[history[j]].men & move.men)
          required |= 1U << j;
      std::vector<Ideal> extended = ideals;
      for (auto ideal : ideals)
        if ((ideal.steps & required) == required)
          extended.push_back(
              {ideal.steps | (1U << history.size()), ideal.units | move.units});
      history.push_back(k);
      visit(next, used | newly, extended, next_causal);
      history.pop_back();
    }
    if (proper_only)
      save(ideals, bound_completions(who, used, ideals, causal));
    else if (terminal)
      save(ideals, 0);
  }

public:
  Enumeration(int size, int complete_pairs, bool restricted, int score_floor,
              int max_cost, int opposite)
      : n(size), pairs(complete_pairs),
        used_limit(size + 2 * complete_pairs + max_cost +
                   (opposite == 3 ? 4 : 6)),
        opposite_coefficient(opposite), proper_only(restricted),
        suffix(size - complete_pairs, score_floor, used_limit) {
    if (n < 1 || n > 6 || pairs < 0 || 2 * pairs > n || n - pairs > 4 ||
        (proper_only && n != 6))
      throw std::invalid_argument("unsupported component");
    for (int mask = 1; mask < (1 << n); ++mask) {
      std::vector<int> cycle;
      int units = 0;
      for (int i = 0; i < n; ++i)
        if (mask & (1 << i)) {
          cycle.push_back(i);
          units |= 1 << (i < 2 * pairs ? i / 2 : i - pairs);
        }
      if (cycle.size() < 2)
        continue;
      do {
        moves.push_back({cycle, mask, units});
      } while (std::next_permutation(cycle.begin() + 1, cycle.end()));
    }
  }
  void run() {
    std::array<int, 6> identity{};
    std::iota(identity.begin(), identity.end(), 0);
    std::uint64_t used = 0;
    for (int i = 0; i < n; ++i) {
      used |= std::uint64_t{1} << (n * i + i);
      if (i < 2 * pairs)
        used |= std::uint64_t{1} << (n * i + (i ^ 1));
    }
    // Units 0 and 1. The two minimal patterns for coefficient three are
    // equivalent by relabeling within either unit. For four, also exchange
    // the two unit names when reading the resulting boundary table.
    for (int i = 0; i < 4; ++i)
      for (int w = 0; w < 4; ++w) {
        if (i / 2 == w / 2)
          continue;
        if ((i % 2 == w % 2) || (opposite_coefficient == 4 && i < 2))
          used |= std::uint64_t{1} << (6 * i + w);
      }
    visit(identity, used, {{0, 0}}, {});
    std::sort(frontier.begin(), frontier.end());
    for (const auto &row : frontier) {
      for (int i = 0; i < 16; ++i)
        std::cout << (i ? " " : "") << row[i];
      std::cout << '\n';
    }
    std::cerr << n << ' ' << pairs << ' ' << nodes << ' ' << frontier.size()
              << '\n';
  }
};
int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  int coefficient = std::atoi(argv[1]), cost = std::atoi(argv[2]);
  if ((coefficient != 3 && coefficient != 4) || cost < 0 || cost > 24)
    return 2;
  Enumeration(6, 3, true, 0, cost, coefficient).run();
}
