// Enumerate possible intersections with a four-dimensional binary subspace.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Point = unsigned;
constexpr int ambient = 20;
constexpr int max_groups = 128;
std::vector<Point> pool;
std::vector<std::vector<int>> incidence(1u << ambient);
std::array<Point, 16> flat{};
std::array<int, max_groups> counts{}, cap{};
int best = 0, target_loss = 0, groups = 0;
std::set<std::string> profiles;

void search(int start, int depth, int loss) {
    best = std::max(best, loss);
    if (loss >= target_loss) {
        std::string profile;
        for (int g = 0; g < groups; ++g) {
            int r = 0;
            while (r < cap[g] && (1 << (r+1)) - 1 <= counts[g]) ++r;
            profile.push_back(char('0' + r));
        }
        profiles.insert(profile);
    }
    if (depth == 4) return;
    int size = 1 << depth;
    for (int i = start; i < int(pool.size()); ++i) {
        Point x = pool[i];
        if (std::find(flat.begin(), flat.begin()+size, x) != flat.begin()+size) continue;
        int gain = 0;
        // The new coset is disjoint from the old flat.
        for (int k = 0; k < size; ++k) {
            Point added = x ^ flat[k];
            flat[size+k] = added;
            for (int g : incidence[added]) {
                ++counts[g];
                // Number of nonzero points = 2^rank - 1.
                if (counts[g] < (1 << cap[g]) && ((counts[g]+1) & counts[g]) == 0)
                    ++gain;
            }
        }
        search(i+1, depth+1, loss+gain);
        for (int k = 0; k < size; ++k)
            for (int g : incidence[flat[size+k]]) --counts[g];
    }
}

int main(int argc, char** argv) {
    int budget = argc == 2 ? std::stoi(argv[1]) : 47;
    int penalty;
    if (!(std::cin >> groups >> penalty) || groups < 1 || groups > max_groups || penalty < 0)
        return 1;
    int total = 0;
    for (int g = 0; g < groups; ++g) {
        int d;
        if (!(std::cin >> d >> cap[g]) || d < 0 || d > ambient ||
            cap[g] < 0 || cap[g] > std::min(4,d)) return 1;
        std::vector<Point> span(1,0);
        total += d;
        for (int i = 0; i < d; ++i) {
            Point x;
            if (!(std::cin >> x) || !x || x >= (1u << ambient)) return 1;
            int size = int(span.size());
            for (int k = 0; k < size; ++k) span.push_back(span[k]^x);
        }
        std::sort(span.begin(), span.end());
        if (std::adjacent_find(span.begin(), span.end()) != span.end()) return 1;
        for (Point x : span) {
            if (!x || !cap[g]) continue;
            if (incidence[x].empty()) pool.push_back(x);
            incidence[x].push_back(g);
        }
    }
    target_loss = total - penalty - budget;
    search(0, 0, 0);
    for (auto const& s : profiles) std::cout << "profile " << s << '\n';
    std::cout << total << " initial rank, " << best << " savings bound, "
              << total-best-penalty << " products required\n";
}
