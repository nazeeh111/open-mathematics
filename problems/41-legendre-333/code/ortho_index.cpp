#include <iostream>
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <vector>
#include <fstream>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using Vec=array<int,13>;
static void need(bool v){if(!v)exit(2);}
static U key(const Vec& a){
    U u=0,best=~U(0);
    for(int j=0;j<12;j++)u=(u<<4)+((a[j]+9)/2);
    for(int i=0;i<12;i++){
       best=min(best,u);u=((u<<4)&((U(1)<<48)-1))+(u>>44);
    }
    return (U((a[12]+9)/2)<<48)+best;
}
static vector<U> hits;
static void put(const Vec& x,const Vec& y){
    int x0=0;bool constant=true;
    for(int j=0;j<13;j++){
       x0+=(j==12?1:3)*(((x[j]+12)%4)==1?1:-1);
       if((x[j]-1)%3!=0)constant=false;
    }
    int f=x0==-11?1:x0==1?2:x0==-7?4:x0==5?8:0;
    if(!f)return;
    U w=key(y);
    hits.push_back((w<<4)+f);
    if(constant){
        cerr<<w<<" "<<x0;
        for(int a:x)cerr<<" "<<a;
        for(int a:y)cerr<<" "<<a;
        cerr<<"\n";
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Vec x,y;
    U n=0;
    while(cin>>x[12]){
        for(int i=0;i<12;i++)need(bool(cin>>x[i]));
        char c;need(bool(cin>>c)&&c=='|'&&bool(cin>>y[12]));
        for(int i=0;i<12;i++)need(bool(cin>>y[i]));
        ++n;put(x,y);put(y,x);
    }
    need(n==1777795);
    sort(hits.begin(),hits.end());

    int curr=0;
    for(size_t l=0,r;l<hits.size();l=r){
       U k=hits[l];
       r=l+1;while(r<hits.size()&&(k>>4)==(hits[r]>>4))k|=hits[r++];
       cout.write(reinterpret_cast<const char*>(&k),sizeof(U));
       ++curr;
    }
    cout.flush();need(cout.good());
    cerr<<"done "<<n<<" "<<hits.size()<<" "<<curr<<endl;
}
