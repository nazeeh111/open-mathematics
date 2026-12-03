// Recompute supported filter counts by enumerating ideals of each prefix.
#define CUT_CHAIN_SIDE_CAP
#define main cutChainFastMain
#include "cut-chain-fast.cpp"
#undef main

struct Audit {
    Run run{0};
    int cuts=0,listed=0,tight=0;
    int leastMargin=1000000000;
    bool useReal;
    explicit Audit(bool real):useReal(real){if(real)run.loadSideTable();}
    void test(const std::vector<int> &prefix,const Pairs &pending,int stableCount){
        run.length=prefix.size();
        for(int i=0;i<run.length;++i)run.word[i]=run.swaps[prefix[i]];
        auto input=run.cutSideInput(pending);
        int head=0;
        std::array<unsigned,28> prior{};
        for(int i=0;i<run.length;++i){
            head+=__builtin_popcount(static_cast<unsigned>(prefix[i]));
            for(int j=0;j<i;++j)if(prefix[j]&prefix[i])prior[i]|=1U<<j;
        }
        assert(input.remaining==48-head);
        std::array<int,16> h{},masks{};
        for(int t=0;t<16;++t)for(int i=0;i<4;++i)if(t&(1<<i))masks[t]|=pending[i];
        auto ideals=[&](auto &&self,int next,unsigned members,int omitted)->void{
            if(next==run.length){
                for(int t=0;t<16;++t) h[t]+=(omitted&~masks[t])==0;
                return;
            }
            self(self,next+1,members,omitted|prefix[next]);
            if(!(prior[next]&~members))self(self,next+1,members|(1U<<next),omitted);
        };ideals(ideals,0,0,0);
        constexpr int doubletons[6]={3,5,9,6,10,12};
        for(int k=0;k<6;++k)assert(input.key[k]==h[doubletons[k]]-1);
        assert(input.known==std::accumulate(h.begin(),h.end(),0));
        ++cuts;
        if(useReal){
            auto it=run.sideTable.find(input.key);if(it==run.sideTable.end())return;
            int add=it->second[input.remaining];if(add<0)return;
            ++listed;leastMargin=std::min(leastMargin,input.known+add-stableCount);
            assert(input.known+add>=stableCount);
            if(input.known+add==stableCount)++tight;
        }else{
            run.sideTable.clear();assert(!run.sideRulesOutExcess(pending));
            auto &row=run.sideTable[input.key];row.fill(1000000);
            row[input.remaining]=268-input.known;
            assert(run.sideRulesOutExcess(pending));
            ++row[input.remaining];assert(!run.sideRulesOutExcess(pending));
        }
    }
    void profile(const std::array<Row,8> &rounds,int count){
        std::vector<int> word;std::array<unsigned,28> past{};
        for(int t=1;t<8;++t)for(int i=0;i<8;++i){
            int j=std::find(rounds[t-1].begin(),rounds[t-1].end(),rounds[t][i])-rounds[t-1].begin();
            if(i<j)word.push_back((1<<i)|(1<<j));
        }
        assert(word.size()==28);
        for(int i=0;i<28;++i)for(int j=0;j<i;++j)if(word[j]&word[i])past[i]|=past[j]|(1U<<j);
        Pairs pairs{};
        auto visit=[&](auto &&self,int available,int n,unsigned selected,unsigned head)->void{
            if(!available){
                std::vector<int> prefix;
                for(int j=0;j<28;++j)if(head&(1U<<j))prefix.push_back(word[j]);
                Pairs sorted=pairs;std::sort(sorted.begin(),sorted.end());test(prefix,sorted,count);
                return;
            }
            int first=available&-available;
            for(int i=0;i<28;++i){
                int x=word[i];if(!(x&first) || (x&~available))continue;
                if((head&(1U<<i)) || (past[i]&selected))continue;
                pairs[n]=x;
                self(self,available^x,n+1,selected|(1U<<i),head|past[i]);
            }
        };visit(visit,255,0,0,0);
    }
};
int main(int argc,char**){
    Audit audit(argc>1);
    std::ifstream in("latin-maximizers.txt");assert(in);
    int score=0;std::string line;
    while(std::getline(in,line)){
        std::istringstream fields(line);std::string tag;fields>>tag;
        if(tag=="count")fields>>score;
        if(tag!="schedule")continue;
        std::array<Row,8> rounds;
        for(auto &r:rounds){std::string s;fields>>s;for(int m=0;m<8;++m)r[m]=s[m]-'0';}
        audit.profile(rounds,score);
    }
    std::cout<<"independent head-count checks "<<audit.cuts;
    if(audit.useReal)std::cout<<" listed "<<audit.listed<<" minimum_margin "<<audit.leastMargin<<" tight "<<audit.tight;
    std::cout<<"\n";
}
