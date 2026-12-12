// Independently reproduce the common-10 boundary in the normalization
// of Kriebel's LP333_MULTIPLIER_ROW_SUM.md. Use separate integer sign rows.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using W=array<int,9>;
using K=array<int,5>;
using Entry=pair<K,W>;
const W centers[3][2]={
    {{1,1,1,-1,-1,1,-1,1,-1},{1,1,1,1,-1,-1,1,-1,-1}},
    {{-1,1,1,1,1,1,1,1,1},{-1,1,1,1,1,1,1,1,1}},
    {{-1,-1,-1,-1,-1,1,-1,-1,1},{-1,-1,1,-1,1,1,-1,1,1}}
};
static int mode;
static vector<Entry> lists[2];
static W a;
static void words(int t,int i,int s,int p){
    if(p+9-i>585 || abs(1-s)>(9-i)*21)return;
    if(i==9){
        K key{};
        for(int h=0;h<5;h++){
            for(int k=0;k<9;k++)key[h]+=a[k]*a[(k+h)%9];
            if(t)key[h]=(h?-74:594)-key[h];
        }
        lists[t].emplace_back(key,a);return;
    }
    for(int j=-3;j<=3;j++){
        a[i]=centers[mode][t][i]+6*j;
        words(t,i+1,s+a[i],p+a[i]*a[i]);
    }
}
int main(int argc,char**argv){
    mode=argc>1?atoi(argv[1]):0;
    if(mode<0||mode>2)return 1;
    const size_t expected[3]={1756,1008,924};
    for(int t=0;t<2;++t){
        words(t,0,0,0);
        sort(lists[t].begin(),lists[t].end());
    }
    size_t n=0,j=0;
    for(auto& e:lists[0]){
        while(j<lists[1].size()&&lists[1][j].first<e.first)++j;
        for(size_t k=j;k<lists[1].size()&&lists[1][k].first==e.first;++k){
            for(int x:e.second)cout<<x<<" ";
            for(int x:lists[1][k].second)cout<<" "<<x;
            cout<<"\n";++n;
        }
    }
    return n==expected[mode]?0:1;
}
