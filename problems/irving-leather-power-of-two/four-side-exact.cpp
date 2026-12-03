// Score a pure coefficient-four prefix opposite a complementary coefficient four.
#define main six_side_main
#include "six-side-exact.cpp"
#undef main

int main(int argc, char **argv) {
    const int limit = argc > 1 ? std::atoi(argv[1]) : 18;
    if (limit < 8 || limit > 20) return 2;
    int cost;
    int cases = 0;
    std::array<int,21> cap{};
    while (std::cin >> cost) {
        Search search(300000000, limit);
        std::array<int,6> counts{};
        for (int &x : counts) std::cin >> x;
        assert((counts == std::array<int,6>{0,0,0,0,0,4}));
        std::array<int,8> causes{};
        for (int &x : causes) std::cin >> x;
        Bits graph = 0;
        for (int i=0; i<8; ++i) {
            unsigned row;
            std::cin >> row;
            graph |= Bits(row) << (8*i);
        }
        int n;
        std::cin >> n;
        assert(n == 5);
        for (int i=0; i<n; ++i) {
            int live, units;
            std::cin >> live >> units;
            search.ideals[0][i] = {static_cast<unsigned char>(live),static_cast<unsigned char>(units)};
        }
        // H(full)=5, triple counts 5,5,1,1 and pair coefficient sum 4.
        search.visit(graph, causes, 0, cost, n, 16);
        if (search.node > search.cap) return 1;
        if (argc > 2) {
            for (int c=cost; c<=limit; ++c) {
                if (!search.maximum[c]) continue;
                std::cout << "witness " << cases+1 << ' ' << c << ' ' << search.maximum[c];
                for (const Move &move : search.witness[c]) {
                    std::cout << ' ';
                    for (int j=0; j<move.n; ++j) std::cout << move.cycle[j];
                }
                std::cout << '\n';
            }
        }
        for (int c=cost; c<=limit; ++c) cap[c]=std::max(cap[c],search.maximum[c]);
        std::cout << "prefix " << ++cases << " cost " << cost << " nodes " << search.node << std::endl;
    }
    if (cases != 3) return 2;
    for (int c=6; c<=limit; ++c) {
        cap[c]=std::max(cap[c],cap[c-1]);
        std::cout << "cost " << c << " upper " << cap[c] << '\n';
    }
}
