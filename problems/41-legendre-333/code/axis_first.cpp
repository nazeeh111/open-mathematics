// Nine-profiles for all three order-six lifts, then all first sign words
// for the axis action. Input: cosines.txt followed by axis6-input.txt.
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
using I=int64_t;
using T=array<int,3>;
using Y=array<int,9>;
using K=array<int,5>;
static int cs[333];
static void need(bool b){if(!b){cerr<<"inconsistent input\n";abort();}}
static int norm(T a){int e=0;for(int i:a)e+=i*i;return e;}
static Y zip0(T a,T b,T c){
 return {a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]};
}
static K key(Y a){
 K b{};
 for(int h=0;h<5;h++)for(int i=0;i<9;i++)b[h]+=a[i]*a[(i+h)%9];
 return b;
}
static bool least(Y a,bool first){
 for(int u=1;u<=(first?7:1);u+=3)for(int j:{0,3,6}){
    Y b;for(int i=0;i<9;i++)b[i]=a[(i*u+j)%9];
    if(b<a)return false;
 }
 return true;
}
static vector<T> triples(int n,bool special){
 vector<T> out;
 for(int i=-21;i<=21;i+=2)for(int j=-21;j<=21;j+=2){
   T a{i,j,n-i-j};
   if(abs(a[2])>21||norm(a)>579)continue;
   if(special&&any_of(a.begin(),a.end(),[](int x){return (x-1)%12&&(x+1)%12;}))continue;
   out.push_back(a);
 }
 sort(out.begin(),out.end(),[](T a,T b){return norm(a)<norm(b);});
 return out;
}
static map<Y,set<Y>> profiles;
static void nine(T x,T y,bool test64){
 map<K,vector<Y>> query;
 auto a=triples(x[0],true),b=triples(x[1],true),c=triples(x[2],true);
 for(T i:a)for(T j:b)for(T k:c){
    Y w=zip0(i,j,k);auto h=key(w);
    if(least(w,true)&&h[0]<=585)query[h].push_back(w);
 }
 set<pair<Y,Y>> graph;
 map<K,vector<Y>> special;
 if(test64)for(T i:a){
    Y w=zip0(i,{-5,-5,-5},{1,1,1});
    special[key(w)].push_back(w);
 }
 a=triples(y[0],false);b=triples(y[1],false);c=triples(y[2],false);
 for(T i:a)for(T j:b)for(T k:c){
    if(norm(i)+norm(j)+norm(k)>585)break;
    Y v=zip0(i,j,k);
    if(!test64&&!least(v,false))continue;
    K h=key(v);
    for(int r=0;r<5;++r)h[r]=(r?-74:594)-h[r];
    auto it=query.find(h);
    if(it!=query.end()){
       need(!test64);
       for(auto w:it->second)profiles[w].insert(v);
    }
    it=special.find(h);
    if(it!=special.end())for(auto w:it->second)graph.emplace(w,v);
 }
 if(test64){
    T k{-1,1,13},l{-11,-7,13};
    do{
       do{
          need(graph.erase({zip0(k,{-5,-5,-5},{1,1,1}),zip0(l,{1,1,1},{1,1,1})})==1);
       }while(next_permutation(l.begin(),l.end()));
    }while(next_permutation(k.begin(),k.end()));
    need(graph.empty());cerr<<"graph 36 axis64 0\n";
 }
}
// For each t use the three signs in lexicographic order with the
// prescribed sum. The first six digits are on 2^i H_6, the last at j=0.
struct Entry {int id;array<int,18> re,second;};
static int cls[37];
static map<T,vector<Entry>> lists[3];
static void build(string word,int t){
 auto& table=lists[t];table.clear();
 vector<T> options[7];int end=1;
 for(int i=0;i<7;i++){
    int r=2*int(word[3*(i<6?i:12)+t]-'0')-3;
    for(int a:{-1,1})for(int b:{-1,1})for(int c:{-1,1})
       if(a+b+c==r)options[i].push_back({a,b,c});
    end*=int(options[i].size());
 }
 for(int id=0;id<end;id++){
    T col[7],totals{};int n=id;
    for(int i=0;i<7;i++){
       auto& v=options[i];
       col[i]=v[n%v.size()];n/=int(v.size());
       for(int k=0;k<3;++k)totals[k]+=(i==6?1:6)*col[i][k];
    }
    if(norm(totals)>579)continue;
    Entry u{};u.id=id;
    for(int r=0;r<18;r++){
       for(int j=0;j<37;j++)for(int k=0;k<3;k++){
          int h=((t+3*k)*37*(1+3*(r%3))+9*(1<<(r/3))*j)%333;
          u.re[r]+=col[cls[j]][k]*cs[h];
          u.second[r]+=col[cls[j]][k]*cs[(h+111)%333];
       }
    }
    table[totals].push_back(u);
 }
}
static bool passes(const Entry& a,const Entry& b,const Entry& c){
 for(int k=0;k<18;k++){
    I u=a.re[k]+b.re[k]+c.re[k],v=a.second[k]+b.second[k]+c.second[k];
    if(4*(u*u+u*v+v*v)>3*I(25846362)*25846362)return false;
 }
 return true;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int bound;cin>>bound;need(bound==25846028);
 for(int& i:cs)cin>>i;
 cls[0]=6;for(int i=0,k=1;i<36;i++,k=k*2%37)cls[k]=i%6;
 nine({13,-15,3},{-5,3,3},true);
 nine({-9,-1,11},{-11,1,11},false);
 nine({-11,1,11},{-9,-1,11},false);
 map<Y,int> labels;
 int ny=0;
 for(auto& b:profiles){
    cout<<"profile "<<labels.size();
    for(int i:b.first)cout<<" "<<i;
    cout<<" "<<b.second.size();
    for(auto& y:b.second)for(int i:y)cout<<" "<<i;
    cout<<"\n";
    labels.emplace(b.first,int(labels.size()));
    ny+=int(b.second.size());
 }
 cerr<<"axis304 "<<labels.size()<<" "<<ny<<"\n";
 for(int r=0;r<18;r++){
    int id;string s;cin>>id>>s;need(id==r&&s.size()==39&&s.substr(0,18)==s.substr(18,18));
    for(int t=0;t<3;t++)build(s,t);
    int tests=0,keep=0;
    for(auto& v:labels){
       T col[3];auto& y=v.first;
       for(int t=0;t<3;t++)col[t]={y[t],y[3+t],y[6+t]};
       for(auto& a:lists[0][col[0]])for(auto& b:lists[1][col[1]])for(auto& c:lists[2][col[2]]){
          ++tests;if(!passes(a,b,c))continue;
          cout<<r<<" "<<v.second<<" "<<a.id<<" "<<b.id<<" "<<c.id<<"\n";++keep;
       }
    }
    cerr<<"rows "<<r<<" "<<tests<<" "<<keep<<"\n";
 }
}
