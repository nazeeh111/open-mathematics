// For each supplied two-layer image on 5 to 10 wires, enumerate the
// next matching and every maximum fourth matching up to the given limit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int N = 10;
using Row = std::vector<std::pair<int,int>>;
using Array = std::vector<int>;
using Table = std::array<std::uint16_t,1<<N>;

void require(bool test) {
    if (!test) throw std::runtime_error("fourth layer enumeration");
}

int apply_row(const Row& r, int x) {
    for (auto [i,j] : r)
        if ((x >> i & 1) && !(x >> j & 1))
            x ^= (1<<i) | (1<<j);
    return x;
}

void match(int free, Row& row, std::vector<Row>& list) {
    if (!free) {
        list.push_back(row);
        return;
    }
    int i = __builtin_ctz(free);
    free ^= 1<<i;
    match(free,row,list);
    for (int left=free; left; left&=left-1) {
        int j=__builtin_ctz(left);
        row.emplace_back(i,j);
        match(free^(1<<j),row,list);
        row.pop_back();
    }
}

void print(const Row& r) {
    for (auto [i,j] : r) std::cout<<' '<<i+1<<','<<j+1;
}

void enumerate(int n, int limit, int count) {
    require(5<=n && n<=N && 0<limit && count>0);
    int mask = (1<<n)-1;
    std::vector<Row> third, fourth;
    Row r;
    match(mask,r,third);
    for (const auto& m:third) if (int(m.size())==n/2) fourth.push_back(m);
    std::vector<Table> data(fourth.size());
    for (unsigned k=0; k<fourth.size(); ++k)
        for (int x=0; x<=mask; ++x)
            data[k][x] = apply_row(fourth[k],x);
    std::cout<<"layers "<<third.size()<<' '<<fourth.size()<<std::endl;

    for (int id=0; id<count; ++id) {
        int total;
        require(bool(std::cin >> total) && total>0 && total<=mask+1);
        Array input(total);
        for (int& x : input) require(bool(std::cin >> x) && x>=0 && x<=mask);
        int trials=0, emitted=0;
        std::array<int,1<<N> seen{};
        int epoch=0;
        bool active[N][N] = {};
        for (int i=0; i<n; ++i)
            for (int j=i+1; j<n; ++j)
                for (int x : input)
                    if ((x>>i&1) && !(x>>j&1)) active[i][j]=true;
        for (const auto& row : third) {
            bool skip=false;
            for (auto [i,j] : row) if (!active[i][j]) skip=true;
            if (skip) continue;
            ++trials;
            ++epoch;
            Array mid;
            for (int x : input) {
                int y=apply_row(row,x);
                if (seen[y]!=epoch) {
                    seen[y]=epoch;
                    mid.push_back(y);
                }
            }
            for (unsigned k=0; k<fourth.size(); ++k) {
                // There are at most 9496 * (945+1) epochs per input domain.
                ++epoch;
                int size=0;
                for (int x : mid) {
                    int y=data[k][x];
                    if (seen[y]==epoch) continue;
                    seen[y]=epoch;
                    if (++size>limit) break;
                }
                if (size<=limit) {
                    std::cout<<"case "<<id<<' '<<mid.size()<<' '<<size<<" |";
                    print(row);
                    std::cout<<" |";
                    print(fourth[k]);
                    std::cout<<'\n';
                    ++emitted;
                }
            }
        }
        std::cout<<"done "<<id<<' '<<trials<<' '<<emitted<<std::endl;
    }
}
} // namespace

int main() {
    int width, limit, count;
    while (std::cin >> width >> limit >> count) enumerate(width,limit,count);
    return 0;
}
