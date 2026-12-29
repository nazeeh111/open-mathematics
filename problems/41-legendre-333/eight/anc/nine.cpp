// Verify every pair of length-nine margins with integral
// primitive powers and mass at most eight in the half-difference.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using W=array<int,9>;
using T=array<int,3>;
using Q=array<int,5>;
using P=array<W,2>;
int sq(T w){int s=0;for(int c:w)s+=c*c;return s;}
int lag(W v,int k){
    int s=0;
    for(int i=0;i<9;i++)s+=v[i]*v[(i+k)%9];
    return s;
}
vector<T> choices(int sum){
    vector<T> out;
    for(int i=-23;i<=23;i+=2)for(int j=-23;j<=23;j+=2){
        T u={i,j,sum-i-j};
        if(sq(u)<=579)out.push_back(u);
    }
    return out;
}
map<Q,set<W>> pool;
void words(T m){
    auto A=choices(m[0]),B=choices(m[1]),C=choices(m[2]);
    for(auto a:A)for(auto b:B){
        int pair=sq(a)+sq(b);
        for(auto c:C){
            int n=pair+sq(c);if(n>585)continue;
            W v={a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]};
            int h=lag(v,1);
            if(lag(v,2)!=h||lag(v,4)!=h)continue;
            Q q={n,h,h,lag(v,3),h};
            for(int u:{1,2,4,5,7,8})for(int t=0;t<9;t++){
                W w{};for(int j=0;j<9;j++)w[j]=v[(u*j+t)%9];pool[q].insert(w);
            }
        }
    }
}
int main(){
    map<int,set<T>> totals;
    for(int i=-21;i<=21;i+=2)for(int j=i;j<=21;j+=2){
        T c{i,j,1-i-j};
        if(c[2]>=j&&sq(c)<446)totals[sq(c)].insert(c);
    }
    int generated=0;
    for(auto& z:totals)if(totals.count(446-z.first))
        for(auto w:z.second){words(w);generated++;}
    long long pairs=0,near=0,reduced=0,outputs=0;
    set<P> normal;
    for(auto& [corr,vs]:pool){
        Q p={594,-74,-74,-74,-74};
        for(int i=0;i<5;i++)p[i]-=corr[i];
        if(!pool.count(p))continue;
        outputs+=vs.size();
        for(auto a:vs)for(auto b:pool[p]){
            pairs++;
            W x{},y{};int mass=0;
            T u{};
            for(int i=0;i<9;i++){
                x[i]=(a[i]-b[i])/2;y[i]=(a[i]+b[i])/2;
                mass+=abs(x[i]);u[i%3]+=x[i];
            }
            if(mass>8)continue;
            near++;
            if(!is_sorted(u.begin(),u.end()))continue;
            reduced++;
            assert((u==T{-3,0,3})&&mass==8);
            assert((corr[0]-corr[3]==364||corr[0]-corr[3]==304));
            for(int j=0;j<9;j++)assert(abs(x[j])<=1);
            if(x[7]==0)normal.insert({x,y});
        }
    }
    cout<<"totals "<<generated<<" words "<<outputs<<" pairs "<<pairs<<" close "<<near
        <<" ordered "<<reduced<<" missing 7 "<<normal.size()<<"\n";
    for(auto pair:normal){
        for(auto w:pair)for(int c:w)cout<<c<<" ";
        cout<<"\n";
    }
}
