// Second enumeration for auditing the centres. Scan the allowed exchanges
// directly. No upper, lower or swapped input, or span bound, is used.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

namespace {
int n, d, all, count_rows;
bool centre = false;
int offset = 1;
using Gate = pair<int,int>;
using Layer = vector<Gate>;
Layer gates[8];
bool ban[8][9][9], used[8][9];
vector<int> words;

void require(bool test) {
    if (!test) throw runtime_error("direct enumeration check failed");
}

bool swap_on(int x, int i, int j) {
    return (x >> i & 1) && !(x >> j & 1);
}

int apply_row(int x, int t) {
    for (auto [i,j] : gates[t])
        if (swap_on(x,i,j)) x ^= (1 << i) | (1 << j);
    return x;
}

bool sorted(int x) {
    for (int i = 1; i < n; ++i) if (swap_on(x,i-1,i)) return false;
    return true;
}

void set_gate(int t, int i, int j) {
    require(!used[t][i] && !used[t][j] && !ban[t][i][j]);
    used[t][i] = used[t][j] = true;
    gates[t].emplace_back(i,j);
}

void undo(int t, int i, int j) {
    require(gates[t].back() == Gate(i,j));
    gates[t].pop_back();
    used[t][i] = used[t][j] = false;
}

void complete(int t, int i) {
    if (t == d) {
        ++count_rows;
        for (int x=0; x<=all; ++x) {
            int y=x;
            for (int u=0; u<d; ++u) y=apply_row(y,u);
            require(sorted(y));
        }
        for (int u=centre?2:0; u<d; ++u) {
            string s = string("012345678").substr(0,n);
            for (auto [a,b] : gates[u]) swap(s[a],s[b]);
            cout << s;
        }
        cout << '\n';
        return;
    }
    while (i < n && used[t][i]) ++i;
    if (i == n) {
        complete(t+1,0);
        return;
    }
    complete(t,i+1);
    for (int j=i+1; j<n; ++j) if (!used[t][j] && !ban[t][i][j]) {
        set_gate(t,i,j);
        complete(t,i+1);
        undo(t,i,j);
    }
}

// Take one open inversion, preferring the earliest layer. If it is declined,
// go on with that same word. Only when no open inversion remains is the
// word permanently settled. Later choices cannot affect the settled tests.
void search(size_t p) {
    while (p < words.size()) {
        int x=words[p];
        for (int t=offset; t<d; ++t) {
            for (int j=n-1; j; --j) if (!used[t][j] && !(x >> j & 1))
                for (int i=j-1; i>=0; --i)
                    if (!used[t][i] && !ban[t][i][j] && (x >> i & 1)) {
                        ban[t][i][j]=true;
                        search(p);
                        ban[t][i][j]=false;
                        set_gate(t,i,j);
                        search(p);
                        undo(t,i,j);
                        return;
                    }
            x=apply_row(x,t);
        }
        if (!sorted(x)) return;
        ++p;
    }
    complete(centre?d:1,0);
}
}

int main(int argc, char** argv) {
    if (argc == 2 && string(argv[1]) == "nine") {
        n = 9; d = 7; all = 511; centre = true; offset = 2;
        string key;
        while (cin >> key) {
            require(key.size() == 18);
            for (int t=0; t<2; ++t) for (int i=0; i<n; ++i) {
                int j=key[n*t+i]-'0';
                require(0 <= j && j < n && key[n*t+j]-'0' == i);
                if (i < j) set_gate(t,i,j);
            }
            cout << "opening " << key << '\n';
            words.clear();
            bool seen[512]{};
            for (int i=n-1; i>=0; --i) for (int j=i+1; j<n; ++j) {
                for (int q=0; q<(1<<(j-1-i)); ++q) {
                    int x=(1<<i)+(q<<(i+1))+512-(1<<(j+1));
                    int y=apply_row(apply_row(x,0),1);
                    if (!seen[y] && !sorted(y)) words.push_back(y);
                    seen[y]=true;
                }
            }
            count_rows=0;
            search(0);
            cout << "end " << count_rows << '\n';
            for (int t=0; t<2; ++t) while (!gates[t].empty()) {
                auto [i,j] = gates[t].back();
                undo(t,i,j);
            }
        }
        return 0;
    }
    require(argc == 3);
    n = stoi(argv[1]);
    d = n-1;
    require(n == 6 || n == 7);
    all = (1 << n)-1;
    int k = stoi(argv[2]);
    require(k >= 0 && k <= n/2);
    for (int i=0; i<2*k; i+=2) set_gate(0,i,i+1);
    for (int x=0; x<=all; ++x)
        if (apply_row(x,0) == x && !sorted(x)) words.push_back(x);
    // Priority by first one, working from the opposite end of the interval.
    stable_sort(words.begin(),words.end(),[](int a,int b){
        if (__builtin_ctz(a) != __builtin_ctz(b)) return __builtin_ctz(a) > __builtin_ctz(b);
        return (all-a) < (all-b);
    });
    search(0);
    cerr << n << ' ' << k << ' ' << count_rows << '\n';
}
