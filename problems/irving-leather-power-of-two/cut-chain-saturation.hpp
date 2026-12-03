// Edges are indexed by men and current partner owners.
std::array<bool,4096> smallExhaustible{};

void loadSaturationTable() {
    std::ifstream input("saturation-small.txt");
    std::string bits;
    if (!(input >> bits) || bits.size()!=smallExhaustible.size() ||
        bits.find_first_not_of("01")!=std::string::npos)
        throw std::runtime_error("invalid four-person saturation table");
    for (size_t i=0;i<bits.size();++i) smallExhaustible[i]=bits[i]=='1';
}

bool canSaturate(std::uint64_t graph) const {
    auto reach=graph|diagonal;
    for(int k=0;k<8;++k) {
        const auto row=(reach>>(8*k))&255U;
        reach|=(((reach>>k)&byteOnes)*255U)&(row*byteOnes);
    }
    const auto same=reach & transposeRows(reach);
    if (graph & ~same) return false;

    for(unsigned unseen=255; unseen;) {
        int root=__builtin_ctz(unseen);
        unsigned group=(same>>(8*root))&255U;
        unseen &= ~group;
        if (__builtin_popcount(group)<=4) {
            std::array<int,4> labels{-1,-1,-1,-1};
            int n=0;
            for(unsigned g=group;g;g&=g-1) labels[n++]=__builtin_ctz(g);
            unsigned code=0, bit=1;
            for(int i=0;i<4;++i) for(int j=0;j<4;++j) if(i!=j) {
                if(i<n && j<n && ((graph>>(8*labels[i]+labels[j]))&1)) code|=bit;
                bit<<=1;
            }
            if(!smallExhaustible[code]) return false;
        } else {
            State residual{};
            residual.fresh=graph;
            if(!internalPerfectMatching(residual,group)) return false;
        }
    }
    return true;
}
