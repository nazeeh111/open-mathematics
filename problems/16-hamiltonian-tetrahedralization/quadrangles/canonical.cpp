// Canonical rotations for an independent comparison of plantri runs.
// A P record fixes the site numbered zero in the output.
// On F records maximize the degree of the first site. In either case
// maximize the degree of its first neighbor before comparing words.
#include "map.hpp"

using namespace disks;
using std::string;

string canonical(const Sphere &s, int point) {
    int start = 0;
    for (int x = 0; x < s.n; ++x) {
        if (point >= 0 && x != point) continue;
        for (int j = 0; j < s.degree[x]; ++j) {
            int y = s.rotation[x][j];
            start = std::max(start, 32 * s.degree[x] + s.degree[y]);
        }
    }
    string best, word;
    word.reserve(7 * s.n);
    for (int root = 0; root < s.n; ++root) {
        if (point >= 0 && root != point) continue;
        for (int j = 0; j < s.degree[root]; ++j) {
            int first = s.rotation[root][j];
            if (32 * s.degree[root] + s.degree[first] != start) continue;
            for (int step : {1, -1}) {
                int queue[limit], from[limit], label[limit], count = 1;
                std::fill(label, label + s.n, -1);
                queue[0] = root;
                from[root] = first;
                label[root] = 0;
                word.clear();
                for (int i = 0; i < count; ++i) {
                    int x = queue[i];
                    if (i) word += ',';
                    int k = 0;
                    while (k < s.degree[x] && s.rotation[x][k] != from[x]) k++;
                    require(k < s.degree[x], "missing return edge");
                    for (int r = 0; r < s.degree[x]; ++r) {
                        int y = s.rotation[x][k];
                        if (label[y] < 0) {
                            label[y] = count;
                            queue[count++] = y;
                            from[y] = x;
                        }
                        word += char('a' + label[y]);
                        k += step;
                        if (k < 0) k = s.degree[x] - 1;
                        if (k == s.degree[x]) k = 0;
                    }
                }
                require(count == s.n, "disconnected map");
                if (best.empty() || word < best) best = word;
            }
        }
    }
    require(!best.empty(), "empty code");
    return best;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    string tag, word;
    Sphere s;
    while (std::cin >> tag) {
        int p = -1;
        if (tag == "P") require(bool(std::cin >> p) && p >= 0, "point");
        else require(tag == "F", "unknown record");
        require(bool(std::cin >> word), "short record");
        s.parse(word);
        require(p < s.n, "bad root");
        std::cout << tag << ' ' << canonical(s, p) << '\n';
    }
    require(std::cin.eof() && !std::cin.bad() && std::cout.flush().good(), "stream error");
}
