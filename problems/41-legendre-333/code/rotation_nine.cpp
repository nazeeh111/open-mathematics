#include <array>
#include <algorithm>
#include <map>
#include <set>
#include <vector>
#include <iostream>
using namespace std;
using W=array<int,9>;using K=array<int,4>;
static W x;static int m,f,g;
static map<K,vector<W>> seen;
static int pairs;
void gen(int j,int sum,int en,int flip){
 if(j==9){
    if(sum!=1||en>585)return;
    K k={};for(int s=1;s<=4;s++){
      for(int i=0;i<9;++i)k[s-1]+=x[i]*x[(i+s)%9];
      if(flip)k[s-1]=-74-k[s-1];
    }
    if(!flip)seen[k].push_back(x);
    else if(seen.count(k)){
       pairs+=int(seen[k].size());
       for(auto& row:seen[k]){cout<<"found "<<f<<" "<<g<<" "<<m<<" ";for(int a:row)cout<<a<<" ";cout<<"| ";for(int j=0;j<9;j++)cout<<x[j]<<(j==8?"":" ");cout<<endl;}
    }
    return;
 }
 int v=((m>>j&1)^flip)?g:f;
 for(int h=0;h<(v?2:1);h++)for(int k:{-1,1}){
    int z=(h?-v:v)+k;
    if(en+z*z+(8-j)>585 || abs(1-sum-z)>(g+1)*(8-j))continue;
    x[j]=z;gen(j+1,sum+z,en+z*z,flip);
 }
}
int main(){
 for(f=0;f<=36;f+=2)for(g=f;g<=36;g+=2){
    if(9*((f-1)*(f-1)+(g-1)*(g-1))>594||9*((f+1)*(f+1)+(g+1)*(g+1))<594)continue;
    pairs=0;int tested=0;
    for(m=0;m<512;++m){
        if((f==g&&m!=0)||__builtin_popcount(m)>4)continue;
        int n=m;
        for(int u:{1,2,4,5,7,8})for(int b=0;b<9;b++){
            int q=0;for(int i=0;i<9;i++)q|=(m>>i&1)<<((u*i+b)%9);
            n=min(n,q);
        }
        if(n<m)continue;
        ++tested;
        seen.clear();gen(0,0,0,0);gen(0,0,0,1);
    }
    cerr<<f<<" "<<g<<" "<<tested<<" "<<pairs<<endl;
 }
}
