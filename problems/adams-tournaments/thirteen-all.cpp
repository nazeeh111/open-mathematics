// Input is the exact audit transcript. Count cycles in the tournament
// and in every single reversal independently of the marked search.
constexpr int n=13;
#include "marked-direct.hpp"
int main(){
    string line;
    int size=0;
    while(getline(cin,line)){
        if(line.find(" rows ")==string::npos)continue;
        istringstream header(line);
        int id=-1;
        string w;
        G g{};
        assert(header>>id>>w && id==size && w=="rows");
        for(auto& row:g)assert(header>>row && row<bit(n));
        assert(!(header>>w));
        for(int i=0;i<n;i++){
            assert(!(g[i]&bit(i)));
            for(int j=0;j<i;j++)assert(((g[i]>>j)^(g[j]>>i))&1);
        }
        uint64_t base=countCycles(g);
        Matrix q=paths(g);
        assert(getline(cin,line));
        istringstream audit(line);
        uint64_t val;
        assert(audit>>w>>val && val==base && w=="original" && audit>>w && w=="after");
        int descending=0,neutral=0,ascending=0;
        cout<<"case "<<id<<" base "<<base<<" rows";
        for(auto a:g)cout<<" "<<a;
        cout<<"\n";
        for(int i=0;i<n;i++)for(unsigned mask=g[i];mask;mask&=mask-1){
            int j=low(mask);
            G h=g;
            h[i]^=bit(j);h[j]^=bit(i);
            uint64_t c=countCycles(h);
            assert(c+1+q[j][i]==base+q[i][j]);
            if(i==12){
                assert(audit>>w && w=="12>"+to_string(j)+"="+to_string(c));
                if(j==11)assert(c>=base);
            }
            descending+=c<base;
            neutral+=c==base;
            ascending+=c>base;
            cout<<i<<" "<<j<<" "<<c<<"\n";
        }
        assert(descending>0 && descending+neutral+ascending==78);
        cout<<"decreasing "<<descending<<" unchanged "<<neutral<<" increasing "<<ascending<<endl;
        ++size;
    }
    assert(size==9);
    cout<<"total tournaments "<<size<<" single reversals "<<78*size<<endl;
}
