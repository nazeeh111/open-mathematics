// Read plantri -a spherical rotations. Prove a facet path for every input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using Mask = std::uint64_t;
const int limit = 24;
static Mask bit(int i) { return Mask{1} << i; }
static int first(Mask m) { return __builtin_ctzll(m); }
static int size(Mask m) { return __builtin_popcountll(m); }
static void require(bool condition, const char* message) {
    if (!condition) { std::cerr << message << '\n'; std::exit(1); }
}

struct Map {
    int n, count = 0;
    std::array<int,limit> degrees{};
    std::array<Mask,limit> incident{};
    std::array<Mask,2*limit> facets{}, adjacent{};
    int boundary[2*limit][limit]{}, length[2*limit]{};
    explicit Map(int order, const std::string& word) : n(order) {
        require(4 <= n && n <= limit, "unsupported number of vertices");
        int successor[limit][limit]{}, owner[limit][limit]{};
        Mask neighbors[limit]{};
        std::size_t start = 0;
        int darts = 0;
        for (int v = 0; v < n; ++v) {
            auto stop = word.find(',', start);
            require((stop == word.npos) == (v == n-1), "bad rotation count");
            if (stop == word.npos) stop = word.size();
            degrees[v] = static_cast<int>(stop-start);
            require(degrees[v] >= 3, "degree below three");
            for (auto i = start; i < stop; ++i) {
                int u = word[i] - 'a';
                require(u >= 0 && u < n && u != v && !(neighbors[v] & bit(u)), "bad neighbor");
                neighbors[v] |= bit(u);
                successor[v][u] = word[i+1 == stop ? start : i+1] - 'a';
            }
            darts += degrees[v];
            start = stop+1;
        }
        for (int u=0; u<n; ++u) {
            for (Mask links = neighbors[u]; links; links &= links-1) {
                int v = first(links);
                require(neighbors[v] & bit(u), "edge missing its reverse");
                if (owner[u][v]) continue;
                int a = u, b = v;
                require(count < 2*limit, "too many faces");
                do {
                    require(!owner[a][b] && !(facets[count] & bit(a)), "invalid facial walk");
                    boundary[count][length[count]++] = a;
                    facets[count] |= bit(a);
                    incident[a] |= bit(count);
                    owner[a][b] = count+1;
                    int c = successor[b][a];
                    a = b; b = c;
                } while (a != u || b != v);
                ++count;
            }
        }
        require(n - darts/2 + count == 2, "rotation has wrong Euler characteristic");
        for (int u=0; u<n; ++u)
            for (Mask links = neighbors[u]; links; links &= links-1) {
                int v = first(links);
                adjacent[owner[u][v]-1] |= bit(owner[v][u]-1);
            }
    }
    static bool extend(const std::array<Mask,2*limit>& edges, int current, Mask left, std::vector<int>& path) {
        path.push_back(current);
        if (!left) return true;
        for (Mask opts=edges[current] & left; opts; opts &= opts-1) {
            int v = first(opts);
            if (extend(edges, v, left ^ bit(v), path)) return true;
        }
        path.pop_back();
        return false;
    }
    void verify(int apex, const std::vector<int>& path) const {
        Mask seen = 0;
        int previous = -1;
        for (int f : path) {
            require(!(seen & bit(f)) && !(facets[f] & bit(apex)), "invalid certificate face");
            seen |= bit(f);
            if (previous >= 0)
                require(size(facets[f] & facets[previous]) == 2, "facets must share two vertices");
            previous = f;
        }
        for (int f=0; f<count; ++f)
            require(bool(seen & bit(f)) != bool(facets[f] & bit(apex)), "missing certificate face");
    }
    bool fan_path(int apex, int offset) const {
        std::array<Mask,2*limit> triangles{}, edges{};
        int cells = 0;
        for (int f=0; f<count; ++f) {
            if (facets[f] & bit(apex)) continue;
            const int k = length[f], root = offset % k;
            for (int i=1; i+1<k; ++i) {
                require(cells < 2*limit, "too many triangles");
                triangles[cells++] = bit(boundary[f][root]) |
                    bit(boundary[f][(root+i)%k]) | bit(boundary[f][(root+i+1)%k]);
            }
        }
        for (int i=0; i<cells; ++i)
            for (int j=0; j<i; ++j)
                if (size(triangles[i] & triangles[j]) == 2) {
                    edges[i] |= bit(j);
                    edges[j] |= bit(i);
                }
        std::vector<int> path;
        for (int i=0; i<cells; ++i) {
            if (!extend(edges, i, (bit(cells)-1) ^ bit(i), path)) continue;
            Mask seen = 0, prev = 0;
            for (int j : path) {
                require(!(seen & bit(j)) && size(triangles[j]) == 3, "invalid triangle certificate");
                if (prev) require(size(prev & triangles[j]) == 2, "invalid triangle transition");
                seen |= bit(j);
                prev = triangles[j];
            }
            require(seen == bit(cells)-1, "unvisited triangle");
            return true;
        }
        return false;
    }
    int solve() const {
        std::vector<int> apices(n), path;
        std::iota(apices.begin(), apices.end(), 0);
        std::stable_sort(apices.begin(), apices.end(), [&](int a, int b) { return degrees[a] > degrees[b]; });
        for (int apex : apices) {
            Mask patch = (bit(count)-1) & ~incident[apex];
            for (Mask starts=patch; starts; starts &= starts-1) {
                int s = first(starts);
                if (extend(adjacent, s, patch ^ bit(s), path)) {
                    verify(apex, path);
                    return 1;
                }
            }
        }
        for (int offset=0; offset<n; ++offset)
            for (int apex : apices)
                if (fan_path(apex, offset)) return 2;
        return 0;
    }
};

int main(int argc, char** argv) {
    require(argc == 4, "usage: check ORDER MIN_DEGREE EXPECTED_COUNT");
    int order = std::stoi(argv[1]), min_degree = std::stoi(argv[2]);
    bool shard = std::string(argv[3]) == "--shard";
    long long expected = shard ? 0 : std::stoll(argv[3]);
    long long total = 0, simplicial = 0, fans = 0;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string word;
    int n;
    while (std::cin >> n) {
        require(n == order && bool(std::cin >> word), "wrong order or truncated record");
        Map map(n, word);
        require(*std::min_element(map.degrees.begin(), map.degrees.begin()+n) >= min_degree, "wrong degree class");
        int method = map.solve();
        if (!method) {
            std::cerr << "Uncertified record " << total+1 << ": " << n << ' ' << word << '\n';
            return 1;
        }
        fans += method == 2;
        ++total;
        simplicial += map.count == 2*n-4;
    }
    require(std::cin.eof() && (shard || total == expected), "incomplete input or unexpected count");
    std::cout << order << ' ' << min_degree << ' ' << total << ' ' << simplicial << ' ' << total-simplicial << ' ' << fans << '\n';
}
