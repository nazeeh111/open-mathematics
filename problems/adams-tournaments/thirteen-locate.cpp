// Locate each reported group in the actual parent list. Recompute
// every marked test for the affected parents and compare the multiset.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#define main census_main
#include "thirteen.cpp"
#undef main
#include <fstream>
#include <map>
#include <set>
#include <sstream>

int main(int argc,char **argv){
    if(argc!=3)return 2;
    ifstream log(argv[1]),reports(argv[2]);
    assert(log && reports);
    vector<Graph> parents=allBases(9,false);
    assert(parents.size()==191536);
    map<Graph,int> ids;
    for(int j=0;j<int(parents.size());j++)assert(ids.emplace(parents[j],j).second);
    array<int,256> expected{},actual{};
    string line;
    int rows=0;
    while(getline(log,line)){
        istringstream in(line);
        unsigned id,ignored;
        string sample,mass,other;
        assert(in>>id && id==unsigned(rows) && id<expected.size());
        for(int j=1;j<=6;j++)assert(in>>ignored);
        assert(in>>expected[id]>>sample>>mass);
        assert(!(in>>other));
        ++rows;
    }
    assert(rows==256);
    map<int,multiset<string>> witness;
    while(getline(reports,line)){
        istringstream in(line);
        string token;
        int d,delta;
        assert(in>>token>>token>>token>>d>>token>>delta>>token);
        assert((d==4||d==5) && delta>=0 && token=="rows");
        H a{};
        for(auto& x:a)assert(in>>x);
        assert(!(in>>token));
        H small{};
        int dlo=11,dhi=-1;
        for(int i=0;i<11;i++){
            small[i]=a[i]&2047;
            dlo=min(dlo,pop(small[i]));
            dhi=max(dhi,pop(small[i]));
        }
        bool dual=dlo>10-dhi;
        if(dual)for(int i=0;i<11;i++)small[i]^=2047^bit(i);
        Graph base{};
        for(int i=0;i<9;i++)base[i]=small[i]&511;
        int j=ids.at(base);
        H h{};
        copy_n(base.begin(),9,h.begin());
        int t=extend(h,9,small[9]&511,1,false);
        int u=extend(h,10,small[10],2,true);
        assert(t && u && h==small);
        ++actual[j%256];
        witness[j].insert(line);
    }
    assert(expected==actual);
    for(auto& [j,lines]:witness){
        ostringstream buffer;
        auto previous=cerr.rdbuf(buffer.rdbuf());
        Stats stats;
        run(parents[j],stats,false);
        cerr.rdbuf(previous);
        istringstream emitted(buffer.str());
        multiset<string> fromSearch;
        while(getline(emitted,line))fromSearch.insert(line);
        assert(fromSearch==lines && stats.bad==lines.size());
        cout<<"parent "<<j<<" group "<<j%256<<" reports "<<lines.size()
            <<" eleven encodings "<<stats.eleven<<endl;
    }
    cout<<"checked "<<witness.size()<<" parents with reports in "<<rows<<" groups"<<endl;
}
