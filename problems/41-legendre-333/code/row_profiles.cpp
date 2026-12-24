// Determine all candidate lists of row sums. Work on one row at a time
// and combine only matching four-lag keys with complementary multisets.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Word=array<int,9>;
using Pair=array<Word,2>;
using Signature=array<int,4>;
using Counts=array<int,12>;
static void need(bool p){if(!p)abort();}
static Word normal(const Word& x,int r){
    Word s=x;
    bool first=true;
    for(int b=0;b<9;b++)for(int k:{r,9-r}){
        Word t{};
        for(int j=0;j<9;j++)t[j]=x[(j*k+b)%9];
        if(first||t<s){s=t;first=false;}
    }
    return s;
}
static Pair reduce(const Word& a,const Word& b){
    Pair ans;
    for(int m:{1,2,4}){
        Pair v{normal(a,m),normal(b,m)};
        if(v[1]<v[0])swap(v[0],v[1]);
        if(m==1||v<ans)ans=v;
    }
    return ans;
}
static Signature key(const Word& a){
    Signature s{};
    for(int i=0;i<4;i++)for(int j=0;j<9;j++)s[i]+=a[j]*a[(j+i+1)%9];
    return s;
}
static map<Counts,set<Pair>> catalog;
static map<Counts,vector<int>> rows;
static set<Counts> entire;
static vector<array<int,2>> vals[5];
static map<pair<Counts,Signature>,vector<Word>> lefts;
static void prepare(Counts m,int ct,int budget,int floor){
    if(ct==9){if(!budget)entire.insert(m);return;}
    for(int v=floor;v<=budget;v++)for(auto p:vals[v]){
        auto z=m;z[p[0]]++;z[p[1]]++;
        prepare(z,ct+1,budget-v,v);
    }
}
static void take_half(const Counts& m,int k,int n,Counts& e){
    if(n==9){
        rows.emplace(e,vector<int>{});
        return;
    }
    if(k>=12)return;
    for(int i=0;i<=m[k]&&n+i<=9;i++){
        e[k]=i;
        take_half(m,k+1,n+i,e);
    }
    e[k]=0;
}
static void generate(const Counts& c){
    // Select the number of positive entries independently at each magnitude.
    vector<int> a;
    for(int k=0;k<12;k++)for(int j=0;j<c[k];j++)a.push_back(1+2*k);
    need(a.size()==9);
    for(int m=0;m<512;m++){
        Word t;int s=0;
        for(int k=0;k<9;k++){
            if(k&&a[k-1]==a[k]&&((m>>(k-1))&3)==2){s=0;break;}
            s+=(t[k]=(m>>k&1)?a[k]:-a[k]);
        }
        if(s!=1)continue;
        sort(t.begin(),t.end());
        int start=t[0];
        do{
            if(t[0]!=start)break;
            if(t[1]>t[8])continue;
            if(t!=normal(t,1))continue;
            lefts[make_pair(c,key(t))].push_back(t);
        }while(next_permutation(t.begin(),t.end()));
    }
}
int main(){
    for(int i=0;i<12;i++)for(int j=i;j<12;j++){
        int x=2*i+1,y=2*j+1,d=x*x+y*y-2;
        if(d%144==0&&d<=576)vals[d/144].push_back({i,j});
    }
    Counts m{};
    prepare(m,0,4,0);
    // Pairing two (1,17) or pairing (17,17) with (1,1) gives the same multiset.
    need(entire.size()==7);
    for(auto& c:entire)take_half(c,0,0,m);
    for(auto& p:rows)generate(p.first);
    set<Pair> found;
    for(auto& c:entire){
        auto& out=catalog[c];
        for(auto& [k,words]:lefts){
            Counts other=c;
            for(int i=0;i<12;i++)other[i]-=k.first[i];
            Signature sig=k.second;for(int& x:sig)x=-74-x;
            auto it=lefts.find({other,sig});if(it==lefts.end())continue;
            for(auto& a:words)for(auto& b:it->second)out.insert(reduce(a,b));
        }
        for(int x:c)cout<<x<<" ";
        cout<<out.size()<<endl;
        found.insert(out.begin(),out.end());
    }
    need(found.size()==6);
    for(int i=0;i<6;i++){
        Pair p;
        for(auto& row:p)for(int& x:row)need(bool(cin>>x));
        need(found.erase(reduce(p[0],p[1]))==1);
    }
    need(found.empty());
    cout<<"six row profiles verified"<<endl;
}
