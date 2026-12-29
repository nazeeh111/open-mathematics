#include <array>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <vector>
#include <map>
#include <set>
using namespace std;
using W=array<int,9>;
using Sig=array<int,5>;
using Trip=array<int,4>;
Sig power(const W& x){
    Sig r{};
    for(int j=0;j<5;++j)
        for(int i=0;i<9;++i)r[j]+=x[i]*x[(i+j)%9];
    return r;
}
vector<Trip> generate(int total){
    vector<Trip> rows;
    for(int i=-23;i<=23;i+=2)for(int j=-23;j<=23;j+=2){
        int k=total-i-j;
        int e=i*i+j*j+k*k;
        if(e<=585)rows.push_back({i,j,k,e});
    }
    return rows;
}
int main(){
    map<Sig,vector<W>> table;
    W x;
    int nx=0;
    while(cin>>x[0]){
        for(int j=1;j<9;j++)cin>>x[j];
        assert(cin);
        Sig p=power(x);
        assert(p[0]<=585);
        for(int i=0;i<5;i++)p[i]=(i==0?594:-74)-p[i];
        table[p].push_back(x);
        ++nx;
    }
    auto a=generate(-13),b=generate(5),c=generate(9);
    int cnt=0,ok=0;
    for(auto u:a)for(auto v:b)for(auto w:c){
        if(u[3]+v[3]+w[3]>585)continue;
        W y{u[0],v[0],w[0],u[1],v[1],w[1],u[2],v[2],w[2]};
        ++cnt;
        auto it=table.find(power(y));
        if(it==table.end())continue;
        for(auto q:it->second){
            ++ok;
            for(int r:q)cout<<r<<" ";
            for(int r:y)cout<<r<<" ";
            cout<<"\n";
        }
    }
    assert(cnt==1914246);
    cerr<<"profiles "<<nx<<" targets "<<table.size()<<" partners "<<cnt<<" hits "<<ok<<endl;
}
