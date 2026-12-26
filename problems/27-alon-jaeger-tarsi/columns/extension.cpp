#include "norm.h"
#include "frames.h"
Grid<10, 3, 4> G;
int ct, got[32], fail;
void test(array<int, 15> x) {
    using enumerate::dot;
    auto &P = enumerate::P;
    int on[31] = {}, cnt[31] = {};
    for (int i = 0; i < 9; i++) {
        cnt[x[i]]++;
        for (int j = 0; j < 31; j++)
            on[j] += !dot(P[x[i]], P[j]);
    }
    ++ct;
    vector<V> A(3, V(10));
    for (int i = 0; i < 3; i++) {
        int a = find(x.begin(), x.begin() + 9, enumerate::picked[i]) - x.begin();
        ensure(a < 9);
        swap(x[i], x[a]);
    }
    for (int j = 0; j < 9; j++)
        for (int i = 0; i < 3; i++)
            A[i][(j + 7) % 10] = P[x[j]][i];
    int tr = 0, rank = 0;
    for (int z = 0; z < 31; z++)
        if (cnt[z] < 2) {
            bool skip = false;
            for (int h = 0; h < 31; h++)
                if (on[h] == 5 && !dot(P[h], P[z])) {
                    skip = true;
                    break;
                }
            if (skip)
                continue;
            for (int i = 0; i < 3; i++)
                A[i][6] = P[z][i];
            ++tr;
            rank = max(rank, G.getRank(A, 200));
            if (rank == 200) {
                got[tr]++;
                break;
            }
        }
    if (rank != 200) {
        fail++;
        cerr << "rank " << rank << " tries " << tr << " ";
        for (int i = 0; i < 9; i++)
            cerr << x[i] << " ";
        cerr << endl;
        throw logic_error("failed");
    }
}
int main() {
    G.prepare();
    enumerate::run(5, 9, 9, 4, 7);
    for (auto x : enumerate::shapes[9])
        test(x);
    ensure(ct == 505 && got[1] == 505);
    cout << ct << " " << got[1] << " " << fail << endl;
}
