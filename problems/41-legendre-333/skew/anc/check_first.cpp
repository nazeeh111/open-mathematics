// Independent enumeration in the cyclic group of order 111. Split the
// six opposite pairs between two equal lists and match their row totals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using V=array<int,12>;
using R=array<int,111>;
using T=array<int,3>;
using U=uint64_t;
static int cosine[333];
static vector<int> freq;
static V apply_table(R a){
    V x{};
    for(int j=0;j<12;j++){
        for(int t=0;t<111;t++)x[j]+=a[t]*cosine[3*((37+t*freq[j])%111)];
    }
    return x;
}
void init(){
    for(int& c:cosine)cin>>c;
    for(int j=1;j<111;j++){
        if(j%3!=1||j%37==0)continue;
        if(j<j*10%111&&j<j*100%111)freq.push_back(j);
    }
    assert(cin&&cosine[0]==1000000&&freq.size()==12);
}
struct Part{
    int n=0,weight=0;
    U code=0;
    V vals{};
};
using Group=array<vector<Part>,37>;
Part combine(Part x,const Part&y){
    x.n+=y.n;x.weight+=y.weight;x.code|=y.code;
    for(int i=0;i<12;i++)x.vals[i]+=y.vals[i];
    return x;
}
vector<Part> list_by[6][10];
void prepare(){
    for(int j=0;j<6;j++)for(int u=0;u<64;u++){
        R a{};
        T vals{};
        for(int t=0;t<3;t++){
            int val=2*((u>>(4-2*t))&3)-3;
            int loc=(37*t+75*(1<<j))%111;
            vals[t]=val;
            for(int h:{1,10,100}){
                int r=h*loc%111;
                a[r]=val;a[111-r]=-val;
            }
        }
        Part L;
        L.vals=apply_table(a);
        L.code=U(u)<<(30-6*j);
        for(int v:vals)L.weight+=abs(v)==3;
        for(int i=1;i<111;i+=3)L.n+=a[i];
        assert(L.n%6==0);L.n/=6;
        list_by[j][(vals[0]+vals[1]+vals[2]+9)/2].push_back(L);
    }
}
int main(){
    init();prepare();
    R center{};center[0]=center[74]=1;center[37]=-1;
    auto v=apply_table(center);
    U all=0,keep=0;int count=0;
    int i;
    while(cin>>i){
        assert(i==count++);
        T aux[2]{};
        for(auto& g:aux)for(int& q:g){cin>>q;q=(q+9)/2;assert(cin&&0<=q&&q<=9);}
        Group first,second;
        for(int t:{0,1}){
            auto& tab=t?second:first;
            auto& u=aux[t];
            for(auto& a:list_by[3*t][u[0]])for(auto& b:list_by[3*t+1][u[1]])
                for(auto& c:list_by[3*t+2][u[2]]){
                    Part x=combine(combine(a,b),c);
                    tab[18+x.n].push_back(x);
                }
        }
        for(int u:{1,2})for(int q=0;q<=36;q++){
            int s=36+u-q;if(s>36)continue;
            for(const auto&a:first[q])for(const auto&b:second[s]){
                if(a.weight+b.weight>9)continue;
                ++all;
                int j=11;
                for(;j>=0;j--){
                    int z=2*(a.vals[j]+b.vals[j]+v[j])+1000000;
                    if(z< -44733500||z>44733500)break;
                }
                if(j>=0)continue;
                ++keep;
                cout<<i<<' '<<(u-1)<<' '<<a.weight+b.weight<<' '<<(a.code|b.code)<<'\n';
            }
        }
    }
    cout<<"total "<<count<<' '<<all<<' '<<keep<<endl;
}
