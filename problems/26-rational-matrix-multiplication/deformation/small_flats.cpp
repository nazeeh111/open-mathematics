// Count the largest number of output slots in a subspace of each rank up to four.
#include <algorithm>
#include <array>
#include <iostream>

using Row = std::array<int, 16>;
using Outputs = std::array<Row, 48>;

struct Basis {
    std::array<Row, 4> rows{};
    std::array<int, 4> pivots{};
    int size = 0;

    Row reduce(Row row) const {
        for (int i = 0; i < size; ++i) {
            int coefficient = row[pivots[i]];
            if (coefficient == 0) continue;
            for (int j = 0; j < 16; ++j)
                row[j] = (row[j] + (3-coefficient)*rows[i][j]) % 3;
        }
        return row;
    }

    bool append(Row row) {
        row = reduce(row);
        auto pivot = std::find_if(row.begin(), row.end(), [](int x){ return x != 0; });
        if (pivot == row.end()) return false;
        int inverse = *pivot; // Both units in F_3 are self-inverse.
        pivots[size] = int(pivot-row.begin());
        for (int& x : row) x = inverse*x % 3;
        rows[size++] = row;
        return true;
    }
};

void count_flats(const Outputs& forms, const Basis& basis, int first,
                 std::array<int,5>& maximum) {
    int size = 0;
    for (const Row& row : forms) size += basis.reduce(row) == Row{};
    maximum[basis.size] = std::max(maximum[basis.size],size);
    if (basis.size == 4) return;
    for (int i = first; i < 48; ++i) {
        Basis next = basis;
        if (next.append(forms[i])) count_flats(forms,next,i+1,maximum);
    }
}

int main() {
    Outputs forms;
    for (Row& row : forms) for (int& x : row) {
        if (!(std::cin >> x)) return 1;
        x = (x%3+3)%3;
    }
    std::array<int,5> maximum{};
    count_flats(forms,Basis{},0,maximum);
    for (int m : maximum) std::cout << m << ' ';
    std::cout << '\n';
}
