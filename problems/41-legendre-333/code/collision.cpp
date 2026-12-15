// If a column sum of a word with an order-three action on its
// nonconstant 9-columns breaks that action in a single orbit,
// normalize the exceptional column to 1, then restore relative decimations.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using R=array<int8_t,37>;
using U=uint64_t;
using F=uint32_t;
constexpr int p=255297337,h=120176940;
static int pw[37],o[12][3];
static void must(bool f){if(!f)abort();}
static F key(const R& a,int k){
 int64_t v=0,w=0;
 for(int j=0;j<37;j++){
    v+=int64_t(pw[(k*j)%37])*a[j];w+=int64_t(pw[((37-k)*j)%37])*a[j];
 }
 return F(((v%p+p)%p)*((w%p+p)%p)%p);
}
struct Entry {F value;int id,k;};
static vector<R> words[5];
static void create(R& a,int i,int q,int s){
 int left=(12-i);
 if(q+3*left>373||abs(s-1)>3*left*5)return;
 if(!left){
    if(s!=1)return;
    must(q>=277&&(q-277)%24==0);
    words[(q-277)/24].push_back(a);return;
 }
 for(int u=-5;u<=5;u+=2){
    for(int v:o[i])a[v]=int8_t(u);
    create(a,i+1,q+3*u*u,s+3*u);
 }
}
static int matches,ok;
static void check(const R& a,int k,const R& b){
 ++matches;
 for(int d=0;d<37;d++){
    int v=0;
    for(int i=0;i<37;i++)
        v+=a[i]*a[(i+d)%37]+b[i*k%37]*b[(i+d)*k%37];
    if(v!=(d==0?650:-18))return;
 }
 ++ok;cout<<"pair "<<k;
 for(int u:a)cout<<" "<<u;
 for(int u:b)cout<<" "<<u;
 cout<<"\n";
}
int main(){
 int64_t v=1;int b=1;
 for(int i=0;i<37;i++){
    pw[i]=int(v);v=v*h%p;
    if(i<36){o[i%12][i/12]=b;b=b*2%37;}
 }
 int sum=0;for(int x:pw)sum=(sum+x)%p;
 must(v==1&&sum==0);
 R a{};
 for(int c:{-5,1,7})for(int x:{-9,9}){
    a[0]=int8_t(c);a[1]=int8_t(-x);a[10]=a[26]=int8_t(x);
    create(a,1,c*c+243,c+x);
 }
 for(int q=0;q<3;q++){
    auto& l=words[q];auto& r=words[4-q];
    vector<Entry> tab;
    for(int i=0;i<int(l.size());i++)for(int k=1;k<=36;k++){
       tab.push_back({key(l[i],k),i,k});
    }
    sort(tab.begin(),tab.end(),[](Entry a,Entry b){return a.value<b.value;});
    matches=ok=0;
    for(auto& x:r){
       F t=(p+668-key(x,1))%p;
       auto j=lower_bound(tab.begin(),tab.end(),t,[](Entry e,F f){return e.value<f;});
       for(;j!=tab.end()&&j->value==t;j++)check(l[j->id],j->k,x);
    }
    cout<<q<<" "<<l.size()<<" "<<r.size()<<" "<<tab.size()<<" "<<matches<<" "<<ok<<endl;
 }
}
