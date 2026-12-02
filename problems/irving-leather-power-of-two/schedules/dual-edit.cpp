#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int n = 8;
constexpr int masks = 1 << n;
using Row = std::array<int,n>;

struct Candidate {
    int wife, husband;
    unsigned requiredWomen, requiredMen;
};

// Enumerate bijections and check each blocking pair unaffected by either edit.
std::vector<Candidate> candidates(int editedWoman, Row identity) {
    std::vector<Candidate> result;
    Row p = identity;
    do {
        Row inverse;
        for (int i = 0; i < n; ++i) inverse[p[i]] = i;
        Candidate candidate{p[0], inverse[editedWoman], 0, 0};
        bool valid = true;
        for (int i = 0; i < n && valid; ++i) {
            for (int w = 0; w < n; ++w) {
                if (w == p[i] || (i == 0 && w == editedWoman)) continue;
                const bool prefersWoman = (i^w) < (i^p[i]);
                const bool prefersMan = (i^w) > (inverse[w]^w);
                if (i == 0) {
                    if (prefersMan) candidate.requiredWomen |= 1u << w;
                } else if (w == editedWoman) {
                    if (prefersWoman) candidate.requiredMen |= 1u << i;
                } else if (prefersMan && prefersWoman) {
                    valid = false;
                    break;
                }
            }
        }
        if (valid) result.push_back(candidate);
    } while (std::next_permutation(p.begin(),p.end()));
    return result;
}

struct Optimum {
    int count;
    Row order;
};

Optimum optimize(const std::vector<Candidate> &pool, int editedWoman, const Row &order) {
    Row preceding{};
    int prefix = 0;
    for (int w : order) {
        preceding[w] = prefix;
        prefix |= 1 << w;
    }

    int gain[n][masks]{};
    for (const Candidate &c : pool) {
        if (preceding[c.wife] & c.requiredWomen) continue;
        unsigned forbidden = c.requiredMen;
        if (preceding[c.wife] & (1 << editedWoman)) forbidden |= 1;
        ++gain[c.husband][forbidden];
    }
    for (auto &row : gain) {
        for (int step = 1; step < masks; step *= 2)
            for (int start = 0; start < masks; start += 2 * step)
                for (int j = start; j < start + step; ++j)
                    row[j+step] += row[j];
    }

    std::array<int,masks> dp{}, first{};
    for (int mask = 1; mask < masks; ++mask) {
        int value = -1;
        for (int choices = mask; choices; choices &= choices-1) {
            int man = __builtin_ctz(choices);
            int suffix = mask ^ (1 << man);
            int trial = dp[suffix] + gain[man][suffix];
            if (trial > value) { value = trial; first[mask] = man; }
        }
        dp[mask] = value;
    }
    Row bestOrder;
    int mask = masks-1;
    for (int &man : bestOrder) {
        man = first[mask];
        mask ^= 1 << man;
    }
    return {dp.back(), bestOrder};
}

int main() {
    Row identity;
    std::iota(identity.begin(),identity.end(),0);
    for (int w = 0; w < n; ++w) {
        const auto pool = candidates(w, identity);
        int best = 0, ties = 0, bestChanged = 0;
        Row order = identity, men{}, women{};
        do {
            Optimum score = optimize(pool, w, order);
            if (order != identity) bestChanged = std::max(bestChanged, score.count);
            if (score.count > best) {
                best = score.count; men = order; women = score.order; ties = 0;
            }
            ties += (score.count == best);
        } while (std::next_permutation(order.begin(),order.end()));
        std::cout << "w " << w << " candidates " << pool.size() << " max " << best
                  << " maximizing_male_orders " << ties << " man_list";
        for (int x : men) std::cout << " " << x;
        std::cout << " woman_list";
        for (int x : women) std::cout << " " << x;
        std::cout << " noncanonical_male_max " << bestChanged << std::endl;
    }
}
