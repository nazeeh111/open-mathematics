// Second enumeration of the unit-circle trace family.
// Construct each layer directly on indices modulo 333 and test in
// increasing frequency order, using all signs in the Fourier sums.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using X=array<int,9>;
using P=array<int,2>;
static int c[333],u[333],v[333];
static int id[333],freq[56];
static void need(bool z){if(!z)exit(2);}
struct Block{U bits;P values[56];};
static map<T,vector<Block>> by[3];
static void fill_layer(int t,const set<T>& targets){
    vector<int> reps;
    for(int j=t;j<333;j+=3)if(j%111&&j<=121*j%333&&j<=322*j%333){
        id[j]=id[121*j%333]=id[322*j%333]=int(reps.size());
        reps.push_back(j);
    }
    need(int(reps.size())==(t?37:36));
    set<U> masks;
    for(int dir=0;dir<12;dir++){
        U cells[11]{};
        for(int j:reps)cells[dir==11?v[j]:(u[j]+dir*v[j])%11]|=U(1)<<id[j];
        for(int k=0;k<2048;k++){
            U mask=0;
            for(int r=0;r<11;r++)if(k>>r&1)mask|=cells[r];
            masks.insert(mask);
        }
    }
    for(U mask:masks){
        bool least=true;
        if(t==1)for(int r:{112,223}){
            U rot=0;
            for(int j:reps)if(mask>>id[j]&1)rot|=U(1)<<id[j*r%333];
            need(masks.count(rot)==1);
            if(rot<mask)least=false;
        }
        if(!least)continue;
        T sums{};
        auto sign=[&](int j){return (j%111?(mask>>id[j]&1):j==0)?-1:1;};
        for(int j=t;j<333;j+=3)sums[j%9/3]+=sign(j);
        if(!targets.count(sums))continue;
        Block b{};b.bits=mask;
        for(int j=t;j<333;j+=3){
            int s=sign(j);
            for(int i=0;i<56;i++){
                int d=j*freq[i]%333;
                b.values[i][0]+=s*c[d];b.values[i][1]+=s*c[(d+111)%333];
            }
        }
        by[t][sums].push_back(b);
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int k;need(bool(cin>>k)&&k==25846028);
    for(int& z:c)need(bool(cin>>z));
    for(int i=0;i<333;i++)need(bool(cin>>u[i]>>v[i])&&min(u[i],v[i])>=0&&max(u[i],v[i])<=10);
    int n=0;
    for(int j=1;j<333;j++)if(j==min({j,333-j,121*j%333,333-121*j%333,322*j%333,333-322*j%333})){
        need(n<56);freq[n++]=j;
    }
    need(n==56);
    set<T> sets[3];
    vector<array<T,3>> rows;
    while(cin>>k){
        X x{};x[0]=k;
        for(int i=1;i<9;i++)need(bool(cin>>x[i]));
        if((x[0]+60)%6!=5 || x[1]<x[2])continue;
        array<T,3> h;
        for(int t=0;t<3;t++){
            h[t]={x[t],x[t+3],x[t+6]};
            sets[t].insert(h[t]);
        }
        rows.push_back(h);
    }
    need(cin.eof()&&rows.size()==28);
    for(int t=0;t<3;t++)fill_layer(t,sets[t]);
    U size=0;
    set<string> hits;
    for(auto x:rows)for(auto& a:by[0][x[0]])for(auto& b:by[1][x[1]]){
        P pair[56];
        for(int i=0;i<56;i++)for(int j=0;j<2;j++)pair[i][j]=a.values[i][j]+b.values[i][j];
        for(auto& q:by[2][x[2]]){
            ++size;
            bool pass=true;
            for(int i=0;i<56;i++){
                int64_t r=pair[i][0]+q.values[i][0],s=pair[i][1]+q.values[i][1];
                if((2*r+s)*(2*r+s)+3*s*s>3LL*25846400*25846400){pass=false;break;}
            }
            if(pass){
                U w[3]={a.bits,b.bits,q.bits};
                string out;
                for(int j=0;j<333;j++)out+=(j%111?(w[j%3]>>id[j]&1):j==0)?'-':'+';
                need(hits.insert(out).second);
            }
        }
    }
    cout<<size<<"\n";
    for(const auto& s:hits)cout<<s<<"\n";
}
