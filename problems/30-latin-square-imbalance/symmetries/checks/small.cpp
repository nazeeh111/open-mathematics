// Complete finite tests for one-transversal extensions at the remaining sizes.
// c++ -O3 -std=c++17 small.cpp -o small && ./small
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr int limit = 12;
using Row = std::array<int, limit>;
int n, b, a, model;
Row op[limit], rank_at, row_choice;
long long tried, passed, partial, full;

void require(bool good) {
    if (!good) throw std::logic_error("finite extension test failed");
}

// Elements are numbered from zero, the identity. The five models of
// order 12 occur in the same order as in the paper.
int multiply(int x, int y) {
    if (model == 0) return (x+y)%n;
    if (n == 9) return (x+y)%3 + 3*((x/3+y/3)%3);
    if (model == 4) {
        int u = y%4;
        // Rotate the nonzero elements of the Klein four-group.
        for (int j = 0; j < x/4; ++j) u = u ? u%3+1 : 0;
        return 4*((x/4+y/4)%3) + (x%4 ^ u);
    }
    const int v = model == 3 ? (x/3+y/3)%4 : (x/3 ^ y/3);
    const bool neg = model != 1 && (x/3)%2;
    return 3*v + (x+(neg ? 3-y%3 : y))%3;
}

void group() {
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            op[i][j] = multiply(i,j);
            require(0 <= op[i][j] && op[i][j] < n);
        }
    for (int i = 0; i < n; ++i) {
        int r = 0, c = 0;
        require(op[0][i] == i && op[i][0] == i);
        for (int j = 0; j < n; ++j) {
            r |= 1 << op[i][j];
            c |= 1 << op[j][i];
            for (int k = 0; k < n; ++k)
                require(op[op[i][j]][k] == op[i][op[j][k]]);
        }
        require(r == (1<<n)-1 && c == r);
    }
}

int old_row(int i, int j) {
    if (j == n) return rank_at[op[i][row_choice[i]]];
    return j == row_choice[i] ? b : rank_at[op[i][j]];
}

// The two old rows of an extension are determined as soon as their
// transversal cells are known. Recompute every distance directly.
bool compatible(int i, int j) {
    int d = 0;
    for (int t = 0; t <= n; ++t)
        d += std::abs(old_row(i,t)-old_row(j,t));
    return d == a || d == a+2;
}

void extend(int i, unsigned columns, unsigned products) {
    ++partial;
    if (i == n) {
        ++full;
        throw std::logic_error("surviving assignment to all old rows");
    }
    for (int c = 0; c < n; ++c) {
        int z = op[i][c];
        if ((columns >> c & 1) || (products >> z & 1)) continue;
        row_choice[i] = c;
        int j = 0;
        while (j < i && compatible(i,j)) ++j;
        if (j == i) extend(i+1,columns|(1u<<c),products|(1u<<z));
    }
}

void check_rank_order() {
    ++tried;
    int S = n*(n+1)/2 - b*(n-b);
    int R = n*n/4+b;
    for (int h = 1; h < n; ++h) {
        int d = 0;
        for (int i = 0; i < n; ++i)
            d += std::abs(rank_at[i]-rank_at[op[h][i]]);
        int twice = a-d;
        require(twice%2 == 0);
        int t = (n-2)*(twice/2)+a-S;
        if (t > R || t+n < (n+1)/2) return;
    }
    ++passed;
    row_choice[0] = 0;
    extend(1,1,1);
}

void run(int size, int kind) {
    n = size;
    a = n*(n+3)/3;
    model = kind;
    group();
    tried = passed = partial = full = 0;
    for (b = n == 12 ? 6 : 0; b <= n/2; ++b) {
        for (int i = 0; i < n; ++i) rank_at[i] = i+(i>=b);
        do {
            check_rank_order();
        } while (std::next_permutation(rank_at.begin()+1,rank_at.begin()+n));
    }
    long long factorial = 1;
    for (int i = 1; i < n; ++i) factorial *= i;
    require(tried == factorial*(n == 12 ? 1 : n/2+1));
    std::cout << n << " model " << kind << " permutations " << tried
              << " passed " << passed << " partial " << partial
              << " complete " << full << std::endl;
}
}

int main() {
    run(3,0);
    run(6,0);
    run(6,2);
    run(9,0);
    run(9,1);
    for (int i = 0; i <= 4; ++i) run(12,i);
}
