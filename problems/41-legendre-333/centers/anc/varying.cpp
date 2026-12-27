// Power classes of order-three rows, and a test for independent centers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,37>;
using T=array<int,3>;
constexpr U full=(U(1)<<37)-1;
constexpr int profiles[2][6][3]={
 {{7,7,1},{7,-1,-7},{-11,-1,-1},{7,-1,-1},{7,-13,1},{1,1,-1}},
 {{7,-1,-1},{7,-7,1},{-11,7,-1},{7,7,1},{1,-1,-13},{1,-1,-1}}
};
U rotate37(U v,int k){return ((v>>k)|(v<<(37-k)))&full;}
int dot(U a,U b){return 37-2*__builtin_popcountll(a^b);}
A ac(U v){A a;for(int s=0;s<37;++s)a[s]=dot(v,rotate37(v,s));return a;}
int mod(int j){return (j+111)%37;}
struct Row{U word;int code,s,kind;};
vector<Row> row;
map<int,vector<int>> allowed;
vector<A> kinds;
int type(U v){A x=ac(v);int k=find(kinds.begin(),kinds.end(),x)-kinds.begin();
 if(k==(int)kinds.size())kinds.push_back(x);
 return k;
}
void build(){
 int chi[37]={},ord[37]={};ord[0]=12;
 for(int x=1;x<37;++x)chi[(x*x)%37]=1;
 for(int x=1;x<37;++x)if(!chi[x])chi[x]=-1;
 for(int h=0,x=1;h<36;++h,x=x*2%37)ord[x]=h%12;
 for(int v=0;v<37;++v)for(int z:{-1,1}){
    U mask=0;
    for(int j=0;j<37;++j){
       int c=chi[(j*j*j+v)%37];
       if((c?c:z)>0)mask|=U(1)<<j;
    }
    type(mask);
 }
 assert(kinds.size()==26);
 for(int l=0;l<8192;++l){
    U x=0;
    for(int j=0;j<37;++j)if((l>>ord[j])&1)x|=U(1)<<j;
    A v=ac(x);
    for(int k=0;k<26;++k)if(v==kinds[k]){
       int s=2*__builtin_popcountll(x)-37;
       allowed[s].push_back(row.size());row.push_back({x,l,s,k});
    }
 }
 assert(row.size()==148&&allowed.size()==8);
}
struct Triple{int p,q,r,u,v;};
U codes[148][148][37];
void prepare(){
 build();
 U c[37],seed=37620491;
 for(U& x:c){seed+=1234567;seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;x=seed;}
 for(int a=0;a<148;++a)for(int b=0;b<148;++b){
   A D;
   for(int d=0;d<37;++d)D[d]=dot(row[a].word,rotate37(row[b].word,d));
   for(int k=0;k<37;++k)for(int d=0;d<37;++d)
       codes[a][b][k]+=c[d]*(D[mod(d-k)]-D[mod(10*d-k)]);
 }
}
A get(Triple t){
 auto [p,q,r,u,v]=t;
 U x=row[p].word,y=row[q].word,z=row[r].word;
 A a;
 for(int d=0;d<37;++d)a[d]=dot(x,rotate37(y,mod(d-u)))+
    dot(y,rotate37(z,mod(d-v)))+dot(z,rotate37(x,mod(d+u+v)));
 return a;
}
bool agree(A a,A b){
 for(int d=1;d<37;++d){
    int d2=d*10%37;
    if(a[d]+b[d]!=a[d2]+b[d2])return false;
 }
 return true;
}
template<class Emit>void each(int k,int t,bool first,Emit emit){
 auto x=profiles[k][t];
 for(int p:allowed[x[0]])for(int q:allowed[x[1]])for(int r:allowed[x[2]]){
    auto a=codes[p][q],b=codes[q][r],c=codes[r][p];
    for(int u=0;u<(first?2:37);++u)
    for(int v=u==0;v<((first&&u==0)?2:37);++v)
       emit(Triple{p,q,r,u,v},a[u]+b[v]+c[mod(-u-v)]);
 }
}
void write(Triple t){for(int i:{t.p,t.q,t.r})cout<<' '<<row[i].code;cout<<' '<<t.u<<' '<<t.v;}
int main(){
 prepare();
 constexpr int sz=1<<20;
 struct Entry {Triple t;U v;int next;};
 long long z=0,P=0;
 for(int k=0;k<2;k++)for(int t=0;t<6;t++){
    vector<int> head(sz,-1);vector<Entry> list;
    int count=0;
    each(k,t,true,[&](Triple a,U h){
       if(!h&&agree(get(a),{})){
          ++count;if(count<=5){cout<<"solo "<<k<<' '<<t;write(a);cout<<"\n";}
       }
       int& j=head[(h>>17)&(sz-1)];list.push_back({a,h,j});j=list.size()-1;
    });
    assert(!count);
    cerr<<"solo "<<k<<' '<<t<<' '<<list.size()<<' '<<count<<' '<<double(clock())/CLOCKS_PER_SEC<<"\n";
    for(int s=t+1;s<6;s++){
       long long h=0;count=0;
       each(k,s,false,[&](Triple a,U x){
          ++h;
          for(int j=head[((-x)>>17)&(sz-1)];j!=-1;j=list[j].next)
             if(list[j].v+x==0&&agree(get(list[j].t),get(a))){
                ++count;
                Triple b=list[j].t;
                set<int> offsets;
                for(auto h:{a,b})for(int d:{h.u,h.v,mod(-h.u-h.v)})if(d)offsets.insert(d);
                if(offsets!=set<int>{1,36}){
                   if(++P<=10){cout<<"other "<<k<<' '<<t<<' '<<s;write(b);write(a);cout<<"\n";}
                }
                auto a0=a;auto u=get(a0),v=get(b);
                a0.u=a0.v=b.u=b.v=0;
                auto ua=get(a0),vb=get(b);
                for(int d=0;d<37;++d)assert(u[d]+v[d]==ua[d]+vb[d]);
             }
       });
       z+=count;
       cerr<<"pairs "<<k<<' '<<t<<' '<<s<<' '<<h<<' '<<count<<' '<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
 }
 cout<<"total "<<z<<' '<<P<<"\n";
}
