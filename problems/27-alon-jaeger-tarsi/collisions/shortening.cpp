// A direct check of the quinary [13,8,5] exclusion used in the paper.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N = 625;
int add[N][N], sub[N][N], dot[N][N], scale[5][N], norm[N];
int digit[N][4], capacity[N], used[N][5], selected[9];
bool safe[N], triple[N][N];
std::vector<int> normals;
std::uint64_t calls[9];

// Four coordinate points, the all-ones point and (1,2,3,4).
// The first coordinate is the least significant digit in base five.
const int H[6] = {1,5,25,125,156,586};
int h;

void tables() {
    for (int x = 0; x < N; ++x) {
        int t = x;
        for (int j = 0; j < 4; ++j, t /= 5) digit[x][j] = t%5;
        for (int a = 1; a <= 4; ++a) {
            for (int j = 3; j >= 0; --j)
                scale[a][x] = 5*scale[a][x] + digit[x][j]*a%5;
            if (x) {
                int j = 0;
                while (digit[x][j] == 0) ++j;
                if (digit[x][j]*a%5 == 1) norm[x] = scale[a][x];
            }
        }
        if (x && norm[x] == x) normals.push_back(x);
    }
    for (int x = 0; x < N; ++x) for (int y = 0; y < N; ++y) {
        for (int j = 3; j >= 0; --j) {
            int a = digit[x][j], b = digit[y][j];
            add[x][y] = add[x][y]*5 + (a+b)%5;
            sub[x][y] = sub[x][y]*5 + (a+5-b)%5;
            dot[x][y] = (dot[x][y] + a*b)%5;
        }
    }
}
void prepare() {
    std::fill(safe, safe+N, true);
    for (int i = 0; i < h; ++i) for (int j = 0; j < h; ++j)
        for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b)
            safe[add[scale[a][H[i]]][scale[b][H[j]]]] = false;
    for (int s : normals) {
        capacity[s] = h;
        for (int j = 0; j < h; ++j) if (!dot[s][H[j]]) --capacity[s];
    }
    for (int a = 1; a < N; ++a) for (int b = 1; b < N; ++b) {
        bool ok = norm[a] != norm[b];
        for (int t = 1; t < 5; ++t) {
            int v = norm[add[a][scale[t][b]]];
            if (std::find(H,H+h,v) != H+h) ok = false;
        }
        triple[a][b] = ok;
    }
}
// The first two selected affine points are zero and the least
// normalized difference. All later differences respect this lower bound.
bool allowed(int n, int x) {
    for (int i = 0; i < n; ++i) {
        int a = sub[x][selected[i]];
        if (!safe[a] || norm[a] < selected[1]) return false;
        for (int j = 0; j < i; ++j) {
            int b = sub[selected[j]][selected[i]];
            if (!triple[a][b]) return false;
            for (int l = 0; l < j; ++l) {
                int c = sub[selected[l]][selected[i]];
                for (int t = 1; t < 5; ++t)
                    if (norm[add[a][scale[t][b]]] == norm[c]) return false;
            }
        }
    }
    for (int s : normals)
        if (used[s][dot[x][s]] >= capacity[s]) return false;
    return true;
}
void put(int x, int change) {
    for (int s : normals) used[s][dot[x][s]] += change;
}
void extend(int n, const std::vector<int>& candidates) {
    ++calls[n];
    if (n == 13-h) throw std::logic_error("completion found");
    int need = 13-h-n, size = static_cast<int>(candidates.size());
    for (int i = 0; i <= size-need; ++i) {
        selected[n] = candidates[i];
        put(selected[n],1);
        std::vector<int> next;
        for (int j = i+1; j < size; ++j)
            if (allowed(n+1,candidates[j])) next.push_back(candidates[j]);
        if (static_cast<int>(next.size()) >= need-1) extend(n+1,next);
        put(selected[n],-1);
    }
}
void check(int k) {
    h = k;
    prepare();
    std::fill(calls,calls+9,0);
    selected[0] = 0;
    put(0,1);
    for (int v : normals) if (safe[v]) {
        selected[1] = v;
        put(v,1);
        std::vector<int> candidates;
        for (int x = 1; x < N; ++x) if (allowed(2,x)) candidates.push_back(x);
        extend(2,candidates);
        put(v,-1);
    }
    put(0,-1);
    std::cout << h << " points at infinity, calls";
    for (int n = 2; n <= 13-h; ++n) std::cout << " " << calls[n];
    std::cout << "\n";
}
}
int main() {
    tables();
    check(5);
    check(6);
}
