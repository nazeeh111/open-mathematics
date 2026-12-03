// Optional threshold-only cut test. Each row is six labeled lower-side entries
// followed by upper-side-plus-mixed caps for remaining costs 0 through 48.
using SideKey=std::array<int,6>;
using SideCaps=std::array<int,49>;
std::map<SideKey,SideCaps> sideTable;
long long sideQueries=0,sideMissing=0,sideSkipped=0;
std::array<int,29> headCost{};

using SideTable = std::map<SideKey,SideCaps>;
#ifdef CUT_CHAIN_DIRECTIONAL_RANK
std::array<SideTable,5> rankTables;
#endif
void readSideTable(const char *name, SideTable &table) {
    std::ifstream file(name);
    if(!file) throw std::runtime_error(std::string("cannot open cut-chain side table: ")+name);
    std::string line;
    while(std::getline(file,line)) {
        auto comment=line.find('#');
        if(comment!=std::string::npos) line.resize(comment);
        std::istringstream fields(line);
        fields>>std::ws;
        if(fields.eof()) continue;
        SideKey key;
        SideCaps caps;
        for(int &x:key) if(!(fields>>x) || x<0) throw std::runtime_error("invalid side key");
        for(int &x:caps) if(!(fields>>x)) throw std::runtime_error("invalid side cap");
        fields>>std::ws;
        if(!fields.eof() || !table.emplace(key,caps).second)
            throw std::runtime_error("invalid or duplicate side row");
    }
    if(table.empty()) throw std::runtime_error("empty cut-chain side table");
}
void loadSideTable() {
    const char *name=std::getenv("CUT_CHAIN_SIDE_TABLE");
    readSideTable(name ? name : "side-cap.txt",sideTable);
#ifdef CUT_CHAIN_DIRECTIONAL_RANK
    for(int q=2;q<=4;++q) {
        std::string path="side-cap-rank-"+std::to_string(q)+".txt";
        readSideTable(path.c_str(),rankTables[q]);
    }
#endif
}

struct SideInput {SideKey key{};int known=0,remaining=0;};
SideInput cutSideInput(const Pairs &pending) {
    const Counts &b=prefixCounts();
    std::array<int,16> actors{},h{};
    for(unsigned t=0;t<16;++t) {
        if(t)actors[t]=actors[t&(t-1)]|pending[__builtin_ctz(t)];
        h[t]=b[actors[t]];
    }
    SideInput result;
    result.known=std::accumulate(h.begin(),h.end(),0);
    result.remaining=48-headCost[length];
    assert(result.remaining>=0 && result.remaining<=48);
    int a=0;
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)
        result.key[a++]=h[(1<<i)|(1<<j)]-1;
    return result;
}
bool sideRulesOutExcess(const Pairs &pending, int remainingRank=-1) {
    ++sideQueries;
    const auto input=cutSideInput(pending);
    const SideTable *table=&sideTable;
#ifdef CUT_CHAIN_DIRECTIONAL_RANK
    if(remainingRank>=2 && remainingRank<=4) table=&rankTables[remainingRank];
#endif
    const auto it=table->find(input.key);
    if(it==table->end()){++sideMissing;return false;}
    const int add=it->second[input.remaining];
    if(add<0)return false;
    if(static_cast<long long>(input.known)+add>268)return false;
    ++sideSkipped;return true;
}
