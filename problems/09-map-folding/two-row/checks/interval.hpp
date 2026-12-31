// A direct implementation of the Boolean grammar. Indices are half open.
// The perimeter has 2n symbols. We keep two copies for wraparound intervals.
#ifndef MAP_INTERVAL_HPP
#define MAP_INTERVAL_HPP
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace mapfold {

inline std::string boundary(const std::string &word) {
    std::string s = "R";
    bool positive = true;
    for (char letter : word) {
        if (letter == 'E' || letter == 'W') {
            s += ((letter == 'E') == positive) ? 'C' : 'R';
            positive = !positive;
        } else if (letter == 'N' || letter == 'S') {
            s += letter;
        } else throw std::invalid_argument("expected a compass word");
    }
    s += 'R';
    for (int i = static_cast<int>(word.size()); i > 0; --i)
        s += s[i] == 'C' ? 'R' : s[i] == 'R' ? 'C' : s[i];
    return s;
}

struct Chart {
    int m;
    std::string s;
    std::vector<int> height, sum;
    std::vector<std::uint8_t> entries;
    explicit Chart(std::string w)
        : m(static_cast<int>(w.size())), s(std::move(w)),
          height(m+1), sum(m+1), entries(std::size_t(m+1)*(m+1)) {
        for (int i = 0; i < m; ++i) {
            height[i+1] = height[i] + (s[i]=='C') - (s[i]=='R');
            int weight = (s[i]=='N') - (s[i]=='S');
            sum[i+1] = sum[i] + (height[i]%2 ? -weight : weight);
        }
    }
    bool zero(int i, int j) const { return sum[i] == sum[j]; }
    std::uint8_t &cell(int i, int j) {
        return entries[std::size_t(i)*(m+1)+j];
    }
    // Only shorter spans are read. A bar switches to the reflected chart.
    void layer(Chart &back, int len) {
        for (int i = 0; i+len <= m; ++i) {
            int j = i+len;
            if (height[j]-height[i] != 1) continue;
            bool ok = len==1;
            if (s[j-1]=='N' || s[j-1]=='S') {
                ok = cell(i,j-1) || (s[i]==s[j-1] && zero(i,j) && cell(i+1,j-1));
            }
            for (int k = i+1; !ok && k+1 < j; ++k) {
                if (cell(i,k)) {
                    if (s[k]=='R' && zero(k+1,j) && cell(k+1,j))
                        ok = true;                                    // x R y
                    if (s[j-1]=='R' && zero(k,j-1) && back.cell(m-j+1,m-k))
                        ok = true;                                    // x reverse(y) R
                }
                if (s[i]=='R' && zero(i,j) && cell(k+1,j) && back.cell(m-k-1,m-i-1))
                    ok = true;                                        // R reverse(x) y
            }
            cell(i,j) = ok;
        }
    }
};

inline std::pair<int,int> stations(const std::string &word) {
    auto ring = boundary(word);
    int period = static_cast<int>(ring.size());
    int m = 2*period;
    auto s = ring + ring;
    Chart a(s), b(std::string(s.rbegin(),s.rend()));
    for (int len = 1; len <= period; ++len) {
        a.layer(b,len);
        b.layer(a,len);
    }

    // Two bits for the two possible exterior sides. A piece may start
    // with a ray even when it has more than one letter.
    constexpr unsigned U=1, F=2;
    std::vector<std::uint8_t> open(std::size_t(m+1)*(m+1));
    auto entry = [&](int i, int j) -> std::uint8_t& {
        return open[std::size_t(i)*(m+1)+j];
    };
    for (int i=0; i<=m; ++i) entry(i,i)=U|F;
    for (int len=1; len<=period; ++len) {
        for (int i=0; i+len<=m; ++i) {
            int j=i+len;
            if (a.height[i]!=a.height[j]) continue;
            unsigned result = s[i]=='N' || s[i]=='S' ? entry(i+1,j) : 0;
            for (int k=i+2; result!=(U|F) && k<=j; ++k) {
                unsigned rest = entry(k,j);
                if (!rest) continue;
                if (s[k-1]=='R') {
                    if (a.cell(i,k-1)) result |= rest & U;
                    if (a.zero(i,k-1) && b.cell(m-k+1,m-i)) result |= rest & F;
                }
                if (s[i]=='R') {
                    if (b.cell(m-k,m-i-1)) result |= rest & U;
                    if (a.zero(i+1,k) && a.cell(i+1,k)) result |= rest & F;
                }
            }
            entry(i,j)=static_cast<std::uint8_t>(result);
        }
    }
    for (int i=0; i<period; ++i) if (s[i]=='R' && a.height[i]%2==0) {
        for (int k=i+1; k<i+period; ++k)
            if (s[k]=='R' && (entry(i+1,k)&U) && (entry(k+1,i+period)&F))
                return {i,k%period};
    }
    return {-1,-1};
}
} // namespace mapfold
#endif
