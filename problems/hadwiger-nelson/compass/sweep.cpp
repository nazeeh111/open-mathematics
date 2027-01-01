// An independent sweep for the fifth-round label certificate.
// No grid of buckets or floating-point operations. Read integer rows x y label.
#include <cstdint>
#include <iostream>
#include <vector>
struct Box { std::int64_t x, y; int label; };
using I = __int128;
int main() {
    constexpr std::int64_t M = std::int64_t{1} << 49;
    std::vector<Box> a;
    Box p{};
    for (;;) {
        std::cin >> std::ws;
        if (std::cin.eof()) break;
        if (!(std::cin >> p.x >> p.y >> p.label)) return 6;
        if (p.x < -8*M || p.x > 8*M || p.y < -8*M || p.y > 8*M ||
            p.label < 0 || p.label > 2) return 2;
        if (!a.empty() && (a.back().x > p.x ||
            (a.back().x == p.x && a.back().y >= p.y))) return 3;
        a.push_back(p);
    }
    if (a.size()!=82952 || !std::cin.eof()) return 4;
    // Unit distance between exact points implies a centre difference
    // of length in [M-3,M+3] by the triangle inequality.
    const I lo = I(M-3)*(M-3), hi = I(M+3)*(M+3);
    std::int64_t hits=0;
    for (std::size_t j=0; j<a.size(); ++j) {
        for (std::size_t k=j+1; k<a.size(); ++k) {
            const auto x=a[k].x-a[j].x, y=a[k].y-a[j].y;
            if (x>M+3) break;
            if (y>M+3 || y< -M-3) continue;
            const I square = I(x)*x+I(y)*y;
            if (square < lo || square > hi) continue;
            if (a[j].label == a[k].label) {
                std::cerr<<"label conflict "<<j<<" "<<k<<"\n";
                return 1;
            }
            ++hits;
        }
    }
    std::cout<<a.size()<<" boxes, "<<hits<<" candidate edges, three colours\n";
    return hits==192168?0:5;
}
