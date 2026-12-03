// Partition the disjoint search subtrees at one fixed advance depth.
int shardCount=1, shardIndex=0;
static int shardParameter(const char *name) {
    const char *value=std::getenv(name);
    if (!value) throw std::runtime_error(std::string("missing ")+name);
    std::size_t used=0;
    int number=std::stoi(value,&used);
    if (value[used]!='\0') throw std::runtime_error(std::string("invalid ")+name);
    return number;
}
void configureShard() {
    static_assert(CUT_CHAIN_SHARD_DEPTH>=1 && CUT_CHAIN_SHARD_DEPTH<=chainRank);
    shardCount=shardParameter("CUT_CHAIN_SHARD_COUNT");
    shardIndex=shardParameter("CUT_CHAIN_SHARD_INDEX");
    if (shardCount<=0 || shardIndex<0 || shardIndex>=shardCount)
        throw std::runtime_error("invalid shard index or count");
}
bool inShard(const Pairs &pending) const {
    std::uint64_t h=14695981039346656037ULL;
    auto mix=[&](unsigned x) {
        h^=x;
        h*=1099511628211ULL;
    };
    mix((unsigned)length);
    for (int i=0;i<length;++i) mix((unsigned)word[i].code);
    for (int p:pending) mix((unsigned)p);
    return h%(unsigned)shardCount==(unsigned)shardIndex;
}
