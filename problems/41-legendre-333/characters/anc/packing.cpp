#include <cstdio>
#include <array>
#include <iostream>
#include <vector>
#include <cassert>
#include <string>
using namespace std;
using U=unsigned long long;
struct T{int z,i;U a,b;int v[6];};
void codes(T& t){
    for(int j=0;j<6;j++){
        int v=0;
        for(int i=j;i<55;i+=6)v=v*3+((t.a>>i)&1)+2*((t.b>>i)&1);
        t.v[j]=v;
    }
}
// Compare a pair of normalized phase words to all 27 depth changes.
// Six residue classes modulo six suffice to find every pair at distance <=5.
int main(){
    int w,n,g,k,s;string key,line;
    cin>>w>>n;assert(w==55&&n==266655);
    U total=0,like=0,near=0,ident=0;
    while(cin>>g>>k>>key>>s){
        vector<T> all(s);
        assert(key.size()==55);
        for(auto&t:all){
            cin>>t.z>>t.i>>line;
            assert(line.size()==55);
            t.a=t.b=0;
            for(int j=0;j<55;j++){
                if(line[j]=='1')t.a|=1ULL<<j;else if(line[j]=='2')t.b|=1ULL<<j;else assert(line[j]=='0');
            }
            codes(t);
        }
        U M=(1ULL<<55)-1;
        U add[27][3]{};
        for(int p=0;p<27;p++){
            int h=p%3,u=p/3%3,v=p/9;
            for(int i=0;i<55;i++){
                int e=key[i]-'0';
                add[p][((e<3?u:v)+h*e)%3]|=1ULL<<i;
            }
        }
        for(int j=0;j<6;j++){
            vector<int> first(j?19683:59049,-1),link(s);
            for(int i=0;i<s;i++){
                int x=all[i].v[j];link[i]=first[x];first[x]=i;
            }
            for(int p=0;p<27;p++)for(int h=0;h<s;h++){
                auto&t=all[h];U z=M^(t.a|t.b);auto a=add[p];
                U b=(t.a&a[0])|(t.b&a[2])|(z&a[1]);
                U c=(t.b&a[0])|(t.a&a[1])|(z&a[2]);
                int id=0;
                for(int i=j;i<55;i+=6)id=id*3+((b>>i)&1)+2*((c>>i)&1);
                for(int r=first[id];r>=0;r=link[r]){
                    auto&y=all[r];++like;
                    if(p==0&&r==h){++ident;continue;}
                    int d=__builtin_popcountll((b^y.a)|(c^y.b));
                    if(d<=5){
                        int a0=6*d+2*((p/3%3!=0)+(p/9!=0));
                        if(near++<20)cout<<"near "<<g<<" "<<k<<" "<<t.z<<" "<<t.i<<" "<<y.z<<" "<<y.i<<" "<<p<<" "<<d<<" "<<a0<<endl;
                    }
                }
            }
        }
        total+=s;
    }
    cout<<"all "<<total<<" candidates "<<like<<" ident "<<ident<<" near "<<near<<endl;
    assert(total==U(n)&&ident==total*6&&near==0&&like==26629110);
}
