constexpr int n=14;
#include "marked-direct.hpp"
// Prime tournament on fourteen labels. Every reversal is recounted.
int main(){
    G g{1662,10108,12152,16240,5856,7872,6784,12559,15985,7296,14528,147,2055,6769};
    auto pop=[](unsigned s){return __builtin_popcount(s);};
    const unsigned all=bit(n)-1;
    for(int i=0;i<n;i++){
        assert(!(g[i]&bit(i)) && g[i] <= all);
        assert(pop(g[i])>=4 && pop(g[i])<=9);
        for(int j=0;j<i;j++)assert(((g[i]>>j)^(g[j]>>i))&1);
    }
    int connectivity=n;
    for(unsigned s=1;s<all;s++){
        bool module=true;
        unsigned nbr=0;
        for(int i=0;i<n;i++){
            if(s&bit(i))nbr|=g[i];
            else if((s&g[i]) && (s&g[i])!=s)module=false;
        }
        if(pop(s)>1)assert(!module);
        if((s|nbr)!=all)connectivity=min(connectivity,pop(nbr&~s));
    }
    assert(connectivity==4);
    assert(pop(g[12])==4);
    unsigned eligible=0;
    for(unsigned w=g[12];w;w&=w-1)
        if(pop(g[12]&g[low(w)])>=2)eligible|=bit(low(w));
    assert(eligible==(bit(11)|bit(0)) && pop(g[11])==4 && pop(g[0])==8);
    uint64_t base=countCycles(g);
    Matrix q=paths(g);
    cout<<"prime 1 connectivity "<<connectivity<<" base "<<base<<" rows";
    for(unsigned r:g)cout<<" "<<r;
    cout<<endl;
    int count=0,dec=0;
    for(int i=0;i<n;i++)for(unsigned w=g[i];w;w&=w-1){
        int j=low(w);
        G h=g;
        h[i]^=bit(j);h[j]^=bit(i);
        auto after=countCycles(h);
        assert(after+1+q[j][i]==base+q[i][j]);
        if(i==12 && j==11)assert(after>base);
        if(i==12 && j==0)assert(after<base);
        cout<<i<<" "<<j<<" "<<after<<"\n";
        count++;
        dec+=after<base;
    }
    assert(count==91 && dec>0);
    cout<<"arcs "<<count<<" decreasing "<<dec<<endl;
}
