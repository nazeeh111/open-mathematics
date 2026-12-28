// Small projection test. Act by reflection modulo 9 on just the first word.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,9>;
using Key=array<int,5>;
Key key(const Row&x){
    Key v{};for(int s=0;s<5;s++)for(int i=0;i<9;i++)v[s]+=x[i]*x[(i+s)%9];
    return v;
}
map<Key,vector<Row>> wanted;
int m[4]{100,100,100,100};long long counta=0,countb=0;
void rows(int i,int sum,int norm,Row&x){
    if(i==5){
        x[0]=1-sum;
        if(norm+x[0]*x[0]>585)return;
        int s0=x[0]+2*x[3],s1=x[1]+x[4]+x[2];
        int rest=446-s0*s0-2*s1*s1;
        if(rest<3)return;
        bool ok=false;
        for(int i=-21;i<=21;i+=2)for(int j=-21;j<=21;j+=2)
            if(i*i+j*j+(1-i-j)*(1-i-j)==rest)ok=true;
        if(!ok)return;
        ++counta;
        Key q=key(x);
        for(int t=0;t<5;t++)q[t]=(t?-74:594)-q[t];
        wanted[q].push_back(x);
        return;
    }
    for(int u=-21;u<=21;u+=2)if(norm+2*u*u<=585){
        x[i]=x[9-i]=u;rows(i+1,sum+2*u,norm+2*u*u,x);
    }
}
void pairtest(){
    for(auto& r:wanted){
        const auto key1=r.first;
        for(auto a:r.second){
            // The half sum/difference has prescribed sum and small one-norm.
            // Finish the assignment at fixed half-word mass.
            for(int side=0;side<2;side++){
                Row p{};int cap=10-side;
                auto find=[&](auto&& self,int i,int mass,int sum,int norm)->void{
                    if(mass+abs(side-sum)>cap||norm+9-i>key1[0])return;
                    if(i==9){
                        if(sum!=side||key(p)!=key1)return;
                        ++countb;m[side]=min(m[side],mass);
                        cout<<"hit "<<side<<" "<<mass;
                        for(int x:a)cout<<" "<<x;
                        for(int x:p)cout<<" "<<x;
                        cout<<'\n';return;
                    }
                    int d=cap-mass;
                    for(int z=-d;z<=d;z++){
                        p[i]=2*z+(side?-a[i]:a[i]);
                        self(self,i+1,mass+abs(z),sum+z,norm+p[i]*p[i]);
                    }
                };
                find(find,0,0,0,0);
            }
        }
    }
}
int main(){
    Row a{};rows(1,0,0,a);cerr<<"count "<<counta<<" "<<wanted.size()<<endl;
    pairtest();
    cerr<<"pairs "<<countb<<" minima "<<m[0]<<" "<<m[1]<<endl;
}
