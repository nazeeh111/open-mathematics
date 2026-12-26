#include "norm.h"
#include "frames.h"
Grid<10, 3, 5> G;
int failures = 0, tries[970];
int main() {
    G.prepare();
    enumerate::run(4, 8, 8, 4, 6);
    auto &P = enumerate::P;
    for (auto x : enumerate::shapes[8]) {
        int m[31] = {};
        for (int j = 0; j < 8; j++) {

            for (int h : enumerate::incident[x[j]])
                m[h]++;
        }
        vector<V> A(3, V(10));
        for (int i = 0; i < 3; i++) {
            int g = find(x.begin(), x.begin() + 8, enumerate::picked[i]) - x.begin();
            ensure(g < 8);
            swap(x[i], x[g]);
        }
        for (int j = 0; j < 8; j++)
            for (int i = 0; i < 3; i++)
                A[i][(j + 7) % 10] = P[x[j]][i];
        V rest;
        for (int a = 0; a < 31; a++)
            for (int b = 0; b <= a; b++) {
                bool ok = true;
                for (int i = 0; i < 31; i++)
                    if (m[i] + !enumerate::dot(P[i], P[a]) + !enumerate::dot(P[i], P[b]) >
                        4)
                        ok = false;
                if (ok)
                    rest.push_back(31 * a + b);
            }
        int best = 0, h = 0;
        for (int key : rest) {
            for (int i = 0; i < 3; i++) {
                A[i][5] = P[key / 31][i];
                A[i][6] = P[key % 31][i];
            }
            h++;
            best = max(best, G.getRank(A, 395));
            if (best == 395)
                break;
        }
        tries[h]++;
        if (best != 395) {
            ++failures;
            for (int i = 0; i < 8; i++)
                cerr << char('A' + x[i]);
            cerr << " tried " << h << " best " << best << endl;
        }
    }
    int tried = accumulate(begin(tries), end(tries), 0);
    ensure(tried == 119 && !failures);
    cout << "extended " << tried << " failures " << failures << endl;
}
