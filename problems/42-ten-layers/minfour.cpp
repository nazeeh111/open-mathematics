// Extend each two-layer representative by an arbitrary third matching.
// Use the pair-sum lower bound of matching.cpp for the last matching.
#include <type_traits>
#define D18_MATCHING_LIBRARY
#include "matching.cpp"

namespace {
constexpr int capacity = 12;
constexpr int states = 1 << capacity;
std::array<std::array<int, states>, capacity/2+1> values{};
// At most 6 pairs per row and fewer than 141,000 partial matchings.
std::array<int, states> marks{};
int width, epoch, attempts;
Layer current;

// Same recurrence as lower() in matching.cpp. Keep one entry per hash
// slot, comparing whole images on lookup. Empty images have value zero.
template<int m> struct Entry {
    Image<m> key{};
    int value = 0;
};
template<int m>
constexpr int log_slots = m == 6 ? 17 : m == 8 ? 17 : 14;
template<int m>
std::array<Entry<m>, 1 << log_slots<m>> saved{};

template<int m>
int estimate(const Image<m>& s) {
    if constexpr (m == 4) {
        return small[s.data[0]];
    } else {
        Entry<m>* slot = nullptr;
        if constexpr (m < 12) {
            U h = 0;
            for (U v : s.data) h = (h + v) * UINT64_C(0x9E3779B97F4A7C15);
            slot = &saved<m>[h >> (64 - log_slots<m>)];
            if (slot->key == s) return slot->value;
        }
        int best = 1 << m;
        for (int j = m-2; j >= 0; --j) {
            Split<m> a;
            split(s, j, a);
            int value = estimate(a[0]) + estimate(a[2]);
            if (value < best) best = std::min(best, value + estimate(a[1]));
            if constexpr (m == 12) {
                // Only ever queried at the root. One candidate at or below
                // the cutoff suffices to request the exact enumeration.
                if (best <= limit) return best;
            }
        }
        if (slot) *slot = {s, best};
        return best;
    }
}

void warm() {
    for (unsigned i = 0; i < 65536; ++i) {
        Image<4> t{};
        t.data[0] = i;
        (void)lower(t);
    }
}

void process(int depth, int count, int available) {
    if (!available) {
        ++attempts;
        std::vector<int> words(values[depth].begin(), values[depth].begin()+count);
        input = &words;
        auto consider = [&](auto size) {
            constexpr int m = decltype(size)::value;
            Image<m> image{};
            for (int x : words) {
                int v = 0;
                for (int t = 0; t < width; ++t)
                    v |= ((x >> t) & 1) << (m-1-t);
                image.insert(v);
            }
            bool possible = estimate(image) <= limit;
            if (width <= 8 || (attempts-1)%1024 == 0) {
                clear_large_tables<m>();
                if (possible != (lower(image) <= limit))
                    throw std::runtime_error("root estimate");
            }
            if (!possible) return;
            clear_large_tables<m>();
            std::vector<int> labels;
            for (int i = m; i > 0; --i) labels.push_back(i);
            std::cout << "try " << count << " " << current.size();
            for (auto [a, b] : current) std::cout << ' ' << a+1 << ' ' << b+1;
            enumerate<m>({image}, labels);
            std::cout << '\n';
        };
        switch (width+width%2) {
            case 6: consider(std::integral_constant<int, 6>()); break;
            case 8: consider(std::integral_constant<int, 8>()); break;
            case 10: consider(std::integral_constant<int, 10>()); break;
            case 12: consider(std::integral_constant<int, 12>()); break;
            default: throw std::runtime_error("unsupported width");
        }
        input = nullptr;
        return;
    }
    int i = 0;
    while (!(available >> i & 1)) ++i;
    available ^= 1<<i;
    process(depth, count, available); // idle
    for (int z = available; z; z &= z-1) {
        int j = 0;
        while (!(z >> j & 1)) ++j;
        bool active = false;
        int next = 0;
        ++epoch;
        for (int t = 0; t < count; ++t) {
            int x = values[depth][t];
            if ((x >> i & 1) && !(x >> j & 1)) {
                active = true;
                x ^= (1<<i) | (1<<j);
            }
            if (marks[x] != epoch) {
                marks[x] = epoch;
                values[depth+1][next++] = x;
            }
        }
        if (!active) continue; // its omission has identical effect
        current.emplace_back(i,j);
        process(depth+1, next, available^(1<<j));
        current.pop_back();
    }
}
} // namespace

int main() {
    small.fill(-1);
    control<capacity>();
    warm();
    int count;
    while (std::cin >> width >> limit >> count) {
        if (width < 5 || width > capacity || count < 1 || count > (1<<width)
            || limit < 0 || limit > (1<<width)) return 1;
        for (int i = 0; i < count; ++i) {
            int x;
            if (!(std::cin >> x) || x < 0 || x >= (1<<width)) return 1;
            values[0][i] = x;
        }
        attempts = 0;
        epoch = 0;
        marks.fill(0);
        process(0, count, (1<<width)-1);
        std::cout << "done " << width << " " << attempts << std::endl;
    }
    return std::cin.eof() ? 0 : 1;
}
