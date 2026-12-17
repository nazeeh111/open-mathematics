// For each tight six-pole with six distinct terminals, find a vector of
// port bits of odd sum. Match pairs by simple paths, then cover the residue.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask=uint32_t;
Mask bit(int i) {return Mask(1)<<i;}
int first(Mask s){return __builtin_ctz(s);}
int parity(Mask s){return __builtin_parity(s);}
using Pairs=array<int,6>;
vector<Pairs> list;
void pairings(Mask left,Pairs pairs={},int i=0) {
    if(!left) { list.push_back(pairs); return; }
    pairs[i]=first(left);left&=left-1;
    for(Mask z=left;z;z&=z-1) {
        pairs[i+1]=first(z);
        pairings(left^bit(first(z)),pairs,i+2);
    }
}
struct Finder {
    int n,m=0,tip[6],endpoints[30]{},a[30]{};
    Mask links[15]{};
    int start[3],finish[3],length[3];
    int known[15]{},success[15]{};
    explicit Finder(const string& row):n(row.at(0)-63){
        if(n<6 || n>15) throw runtime_error("order");
        int p=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i,++p)
            if((row.at(1+p/6)-63)&(32>>(p%6))) {
                if(m>=2*n-3) throw runtime_error("too many edges");
                a[m]=i;endpoints[m]=i^j;
                links[i]|=bit(m);links[j]|=bit(m);++m;
            }
        int k=0;
        for(int i=0;i<n;++i) {
            int d=__builtin_popcount(links[i]);
            if(d==3 && k<6)tip[k++]=i;
            else if(d!=4)throw runtime_error("degree");
        }
        if(k!=6 || m!=2*n-3)throw runtime_error("wrong number of ports");
    }
    bool cycles(Mask left) {
        if(!left)return true;
        int e=first(left),s=a[e];
        return extend(left^bit(e),endpoints[e]^s,s,bit(s),1,3);
    }
    bool grow(Mask left,int i) {
        if(i==3)return cycles(left);
        return extend(left,start[i],finish[i],0,length[i],i);
    }
    bool extend(Mask left,int v,int goal,Mask seen,int need,int index) {
        if(v==goal)return !need && (index==3?cycles(left):grow(left,index+1));
        if(seen&bit(v))return false;
        for(Mask z=links[v]&left;z;z&=z-1) {
            int e=first(z);
            if(extend(left^bit(e),endpoints[e]^v,goal,seen|bit(v),need^1,index))return true;
        }
        return false;
    }
    bool route(int i,int signs) {
        int record=0;
        for(int j=0;j<3;++j) {
            int u=list[i][2*j],v=list[i][2*j+1];
            start[j]=tip[u];finish[j]=tip[v];
            length[j]=parity(signs&(bit(u)|bit(v)));record|=length[j]<<j;
        }
        int tag=1<<record;
        if(!(known[i]&tag)) {
            known[i]|=tag;
            if(grow(bit(m)-1,0))success[i]|=tag;
        }
        return success[i]&tag;
    }
    int find() {
        // Complementing all six bits changes no pair sum.
        for(int signs=1;signs<32;++signs)if(parity(signs)) {
            int i=0;
            while(i<15 && route(i,signs))++i;
            if(i==15)return signs;
        }
        return -1;
    }
};
int main() try {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    pairings(63);
    if(list.size()!=15)throw runtime_error("pairings");
    string row;
    while(getline(cin,row)) {
        int h=Finder(row).find();
        if(h<0){cerr<<"No coherent vector on "<<row<<endl;return 1;}
        cout<<h<<'\n';
    }
    cout.flush();
    if(!cin.eof() || !cout)throw runtime_error("I/O");
    return 0;
} catch(const exception& e) {cerr<<e.what()<<endl;return 1;}
