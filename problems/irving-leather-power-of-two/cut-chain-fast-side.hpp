// Optional threshold-only cut test. Each row is six labeled lower-side entries
// followed by upper-side-plus-mixed caps for remaining costs 0 through 48.
using SideKey=std::array<int,6>;
using SideCaps=std::array<int,49>;
std::map<SideKey,SideCaps> sideTable;
long long sideQueries=0,sideMissing=0,sideSkipped=0;
std::array<int,29> headCost{};

void loadSideTable() {
    const char *name=std::getenv("CUT_CHAIN_SIDE_TABLE");
    std::ifstream file(name ? name : "side-cap.txt");
    if(!file)throw std::runtime_error("cannot open cut-chain side-cap table");
    std::string line;size_t n=0;
    while(std::getline(file,line)){
        ++n;
        auto hash=line.find('#');if(hash!=std::string::npos)line.resize(hash);
        std::istringstream fields(line);
        fields>>std::ws;if(fields.eof())continue;
        SideKey key;SideCaps caps;
        for(int &x:key)if(!(fields>>x) || x<0)throw std::runtime_error("invalid side key at line "+std::to_string(n));
        for(int &x:caps)if(!(fields>>x))throw std::runtime_error("invalid side caps at line "+std::to_string(n));
        fields>>std::ws;
        if(!fields.eof() || !sideTable.emplace(key,caps).second)
            throw std::runtime_error("duplicate or overlong side row at line "+std::to_string(n));
    }
    if(sideTable.empty())throw std::runtime_error("empty cut-chain side-cap table");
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
bool sideRulesOutExcess(const Pairs &pending) {
    ++sideQueries;
    const auto input=cutSideInput(pending);
    const auto it=sideTable.find(input.key);
    if(it==sideTable.end()){++sideMissing;return false;}
    const int add=it->second[input.remaining];
    if(add<0)return false;
    if(static_cast<long long>(input.known)+add>268)return false;
    ++sideSkipped;return true;
}
