// Alternative integral row check for length nine. Compare the squared
// first differences at each lag, using three blocks of three positions.
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Row=array<int,9>;
using Three=array<int,3>;
struct Block{
    Three v;
    int cost;
};
vector<Block> range_of(int total){
    vector<Block> a;
    for(int u=23;u>=-23;u-=2)for(int v=23;v>=-23;v-=2){
        int w=total-u-v;
        int e=u*u+v*v+w*w;
        if(e<=585)a.push_back({{u,v,w},e});
    }
    return a;
}
int energy(const Row&x){
    int e=0;for(int u:x)e+=u*u;
    return e;
}
int diff(const Row&x,int d){
    int s=0;
    for(int j=0;j<9;j++){
        int r=x[j]-x[(j+d)%9];
        s+=r*r;
    }
    return s;
}
int main(){
    // Put the index of a possible first word in the required bucket.
    map<array<int,4>,vector<Row>> rows;
    for(;;){
        Row x;
        if(!(cin>>x[0]))break;
        for(int j=1;j<9;j++)cin>>x[j];
        assert(cin);
        rows[{594-energy(x),1336-diff(x,1),1336-diff(x,4),1336-diff(x,2)}].push_back(x);
    }
    auto a=range_of(-13),b=range_of(5),c=range_of(9);
    int n=0;
    for(auto& z:c)for(auto& v:b)for(auto& w:a){
        int e=z.cost+v.cost+w.cost;
        if(e>585)continue;
        ++n;Row y;
        for(int j=0;j<3;j++){
            y[3*j]=w.v[j];
            y[3*j+1]=v.v[j];
            y[3*j+2]=z.v[j];
        }
        auto it=rows.find({e,diff(y,1),diff(y,4),diff(y,2)});
        if(it==rows.end())continue;
        for(auto& x:it->second)if(diff(x,3)+diff(y,3)==1336){
            for(int t:x)cout<<t<<" ";
            for(int t:y)cout<<t<<" ";
            cout<<"\n";
        }
    }
    assert(n==1914246);
}
