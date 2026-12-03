// Conjugate by the current partners, perform all pending swaps, and close
// the eight-row reachability relation using one 64-bit word.
static std::uint64_t transposeRows(std::uint64_t x) {
    auto t=(x^(x>>7))&0x00AA00AA00AA00AAULL;
    x^=t^(t<<7);
    t=(x^(x>>14))&0x0000CCCC0000CCCCULL;
    x^=t^(t<<14);
    t=(x^(x>>28))&0x00000000F0F0F0F0ULL;
    return x^t^(t<<28);
}
bool enoughReachablePairs(const State &state,const Pairs &pending,int stepsLeft) const {
    auto graph=state.fresh;
    for(int pair:pending){
        const auto &swap=swaps[pair];int i=swap.men[0],j=swap.men[1];
        auto different=((graph>>i)^(graph>>j))&byteOnes;
        graph^=(different<<i)|(different<<j);
    }
    graph&=~diagonal;
#ifdef CUT_CHAIN_SATURATION
    if (!canSaturate(graph)) return false;
#endif
    auto reach=graph|diagonal;
    for(int k=0;k<8;++k) {
        auto row=(reach>>(8*k))&255U;
        auto rowsReachingK=((reach>>k)&byteOnes)*255U;
        reach|=rowsReachingK&(row*byteOnes);
    }
    auto internal=graph&transposeRows(reach);
    if(__builtin_popcountll(graph^internal)>4)return false;
    int room=0;
    for(int i=0;i<8;++i){
        room+=std::min(stepsLeft,__builtin_popcount(static_cast<unsigned>(internal&255U)));
        internal>>=8;
    }
    return room>=4*stepsLeft;
}
