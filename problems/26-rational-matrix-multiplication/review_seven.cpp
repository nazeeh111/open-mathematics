// Independent seven-term census: explicit coordinates, ascending pivots,
// copied bases, and Koszul witnesses over F5 (the primary checker uses F3).
#include <array>
#include <cstdint>
#include <iostream>
#include <set>

using Vector = std::array<int, 16>;
using Basis = std::array<Vector, 16>;
using Matrix = std::array<std::array<int, 48>, 48>;
using Support = std::uint64_t;

Vector factors3[48][3], factors5[48][3];
std::array<int, 7> selected;
std::set<Support> exceptions;
std::uint64_t visited = 0;

bool insert(Basis &basis, Vector vector) {
    for (int column = 0; column < 16; ++column) {
        if (!vector[column]) continue;
        if (!basis[column][column]) {
            if (vector[column] == 2)
                for (int &entry : vector) entry = entry * 2 % 3;
            basis[column] = vector;
            return true;
        }
        int multiplier = vector[column];
        for (int k = column; k < 16; ++k)
            vector[k] = (vector[k] + 3 - multiplier * basis[column][k] % 3) % 3;
    }
    return false;
}

void enumerate(int depth, int first, std::array<Basis, 3> bases,
               unsigned dependent_axes) {
    for (int term = first; term <= 41 + depth; ++term) {
        auto next_bases = bases;
        unsigned next_dependent = dependent_axes;
        for (int axis = 0; axis < 3; ++axis) {
            // A dependent prefix stays dependent after adding more vectors.
            if (!(next_dependent & (1u << axis)) &&
                !insert(next_bases[axis], factors3[term][axis]))
                next_dependent |= 1u << axis;
        }
        selected[depth] = term;
        if (depth < 6) {
            enumerate(depth + 1, term + 1, next_bases, next_dependent);
        } else {
            ++visited;
            if (next_dependent == 7) {
                Support mask = 0;
                for (int index : selected) mask |= Support(1) << index;
                exceptions.insert(mask);
            }
        }
    }
}

int rank5(Matrix matrix) {
    int rank = 0;
    for (int column = 0; column < 48 && rank < 48; ++column) {
        int pivot = rank;
        while (pivot < 48 && !matrix[pivot][column]) ++pivot;
        if (pivot == 48) continue;
        std::swap(matrix[rank], matrix[pivot]);
        int inverse = 1;
        while (inverse * matrix[rank][column] % 5 != 1) ++inverse;
        for (int k = column; k < 48; ++k)
            matrix[rank][k] = matrix[rank][k] * inverse % 5;
        for (int row = rank + 1; row < 48; ++row) {
            int multiplier = matrix[row][column];
            if (!multiplier) continue;
            for (int k = column; k < 48; ++k)
                matrix[row][k] = (matrix[row][k] + 5 -
                                 multiplier * matrix[rank][k] % 5) % 5;
        }
        ++rank;
    }
    return rank;
}

int koszul_rank(Support support, int axis,
                const std::array<Vector, 3> &projection) {
    Matrix matrix{};
    for (int term = 0; term < 48; ++term) {
        if (!(support & (Support(1) << term))) continue;
        std::array<int, 3> projected{};
        for (int row = 0; row < 3; ++row)
            for (int k = 0; k < 16; ++k)
                projected[row] = (projected[row] +
                    projection[row][k] * factors5[term][axis][k]) % 5;
        int a = projected[0], b = projected[1], c = projected[2];
        int skew[3][3] = {{0, 5-c, b}, {c, 0, 5-a}, {5-b, a, 0}};
        for (int block_row = 0; block_row < 3; ++block_row)
            for (int block_column = 0; block_column < 3; ++block_column)
                for (int row = 0; row < 16; ++row)
                    for (int column = 0; column < 16; ++column) {
                        int &entry = matrix[16*block_row + row][16*block_column + column];
                        entry = (entry + skew[block_row][block_column] *
                            factors5[term][(axis+2)%3][row] *
                            factors5[term][(axis+1)%3][column]) % 5;
                    }
    }
    return rank5(matrix);
}

int main() {
    for (int term = 0; term < 48; ++term)
        for (int axis = 0; axis < 3; ++axis)
            for (int coordinate = 0; coordinate < 16; ++coordinate)
                if (!(std::cin >> factors3[term][axis][coordinate]
                              >> factors5[term][axis][coordinate])) return 1;
    enumerate(0, 0, {}, 0);
    std::cerr << "Independent census: " << visited << " subsets, "
              << exceptions.size() << " exceptions\n";
    if (visited != 73629072 || exceptions.size() != 4240) return 2;
    std::array<int, 49> counts{};
    std::uint32_t state = 123456789;
    for (Support support : exceptions) {
        // Output decimal masks for an exact support-set comparison in Python.
        std::cout << support << '\n';
        int score = 0;
        for (int trial = 0; trial < 120 && score < 13; ++trial) {
            std::array<Vector, 3> projection;
            for (auto &row : projection)
                for (int &entry : row) {
                    state = 1664525u * state + 1013904223u;
                    entry = state % 5;
                }
            score = koszul_rank(support, trial % 3, projection);
        }
        if (score < 13) {
            std::cerr << "Uncertified support: " << support << '\n';
            return 3;
        }
        ++counts[score];
    }
    for (int score = 0; score < 49; ++score)
        if (counts[score])
            std::cerr << "F5 Koszul rank " << score << ": " << counts[score] << '\n';
}
