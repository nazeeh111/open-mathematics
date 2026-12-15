// Direct four-lag test in the restricted length-nine alphabets.
// Force the ninth coordinate by the sum, no multiset file or row keys as input.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Key=array<int,4>;
static int x[9],hmin;
static vector<int> vals;
static vector<Key> keys;
static void visit(int i,int mass,int e){
 if(e+(9-i)*hmin>594)return;
 if(i==8){
    int v=1-mass;
    if(e+v*v>594||!binary_search(vals.begin(),vals.end(),v))return;
    x[i]=v;
    Key u{};
    for(int j=0;j<4;j++)for(int k=0;k<9;k++)u[j]+=x[k]*x[(k+j+1)%9];
    keys.push_back(u);
    return;
 }
 for(int a:vals){
    if(e+a*a>594)continue;
    x[i]=a;visit(i+1,mass+a,e+a*a);
 }
}
int main(){
 for(int h:{4,6,9}){
    vals.clear();keys.clear();hmin=594;
    for(int a=-36;a<=36;a+=2*h)for(int s:{-1,1}){
       vals.push_back(a+s);
       hmin=min(hmin,(a+s)*(a+s));
    }
    sort(vals.begin(),vals.end());
    visit(0,0,0);
    auto words=keys.size();
    sort(keys.begin(),keys.end());
    keys.erase(unique(keys.begin(),keys.end()),keys.end());
    for(auto u:keys){
       for(int& a:u)a=-74-a;
       if(binary_search(keys.begin(),keys.end(),u))abort();
    }
    cout<<h<<" "<<words*2<<" "<<keys.size()<<" 0\n";
 }
}
