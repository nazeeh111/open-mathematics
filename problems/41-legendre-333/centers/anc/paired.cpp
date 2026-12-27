// One job per smaller order-three spectral value. No floating point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <set>
#include <vector>
using namespace std;
using Word = array<int,9>;
using Key = array<int,4>;
using Count = int64_t;

struct Triple { int x,y,z,n; };
vector<Triple> triples(int s) {
    vector<Triple> out;
    for (int x=-23;x<=23;x+=2) for (int y=-23;y<=23;y+=2) {
        int z=s-x-y, n=x*x+y*y+z*z;
        if (n<=579) out.push_back({x,y,z,n});
    }
    sort(out.begin(),out.end(),[](auto a,auto b){return a.n<b.n;});
    return out;
}
Key paf(const Word& a) {
    Key c{};
    for(int j=1;j<=4;++j) for(int i=0;i<9;++i) c[j-1]+=a[i]*a[(i+j)%9];
    return c;
}
struct Row {
    Key key;
    Word x;
    bool operator<(const Row& b) const {return key<b.key;}
};
vector<Row> rows(int p,bool complement) {
    vector<Row> out;
    for(int a=-21;a<=21;a+=2) for(int b=-21;b<=21;b+=2) {
        int c=1-a-b;
        if (3*(a*a+b*b+c*c)!=2*p+1 || (b-c)%3 || b>c) continue;
        auto as=triples(a),bs=triples(b),cs=triples(c);
        for(auto u:as) for(auto v:bs) {
            if(u.n+v.n>582) break;
            for(auto w:cs) {
                if(u.n+v.n+w.n>585) break;
                if((b+2*c+3*(u.y+v.y+w.y)+6*(u.z+v.z+w.z))%9) continue;
                Word x={u.x,v.x,w.x,u.y,v.y,w.y,u.z,v.z,w.z};
                if(b==c && lexicographical_compare(x.rbegin(),x.rbegin()+8,x.begin()+1,x.end())) continue;
                Key k=paf(x);
                if(complement) for(int& t:k)t=-74-t;
                out.push_back({k,x});
            }
        }
    }
    sort(out.begin(),out.end());
    return out;
}
#include <cassert>
using U=uint64_t;
using W=array<int,9>;
using M=array<int,8>;
int mod(int x){int r=x%37;return r<0?r+37:r;}
M test(W x,W v){
 M r{};
 for(int j=0;j<9;++j)for(int t=1;t<=4;++t){
   int k=(j+t)%9,h=v[k]-v[j],b=x[j]*x[k]*h;
   r[t-1]+=b;r[t+3]+=b*h;
 }
 for(int& t:r)t=mod(t);return r;
}
int inv[37];
U key(M v,int s){
 int i=0;while(i<8&&!v[i])++i;
 if(i==8)return 0;
 int m=inv[v[i]],u=i<4?m*m*s:m;
 U r=i+1;
 for(int j=i<4?0:4;j<8;++j)if(j!=i)r=37*r+mod(v[j]*(j<4?m:u));
 return r;
}

struct Hash{U id;int m;int next;};
long long groups,hits,dihedral;
int bin(U x){return ((x^((x>>23)*0x8123776d331f4e0bULL))*0x9e3779b97f4a7c15ULL)>>54;}
void test_pair(const W& a,const W& b){
 int head[1024];fill(head,head+1024,-1);Hash vals[256];
 W u{};
 for(int m=0;m<256;++m){
    for(int i=1;i<9;++i)u[i]=m>>(i-1)&1;
    M v=test(a,u);U j=key(v,1);
    int h=bin(j);vals[m]={j,m,head[h]};head[h]=m;
 }
 ++groups;
 for(int m=0;m<256;++m){
    for(int i=1;i<9;++i)u[i]=m>>(i-1)&1;
    M v=test(b,u);U j=key(v,-1);
    for(int r=head[bin(j)];r>=0;r=vals[r].next)if(vals[r].id==j&&(r||m)){
       W w{};for(int i=1;i<9;++i)w[i]=r>>(i-1)&1;
       M q=test(a,w);
       for(int d=1;d<=(m&&r?36:1);++d){
          bool good=true;
          for(int i=0;i<8;++i)if((q[i]+v[i]*(i<4?d:d*d))%37){good=false;break;}
          if(!good)continue;
          ++hits;
          if(hits<=10000){
             cout<<"hit "<<r<<' '<<m<<' '<<d;
             for(auto x:{a,b})for(int i:x)cout<<' '<<i;
             cout<<"\n";
          }
       }
    }
 }
}
W rotate(W w,int k){
 W a,b;for(int i=0;i<9;++i){a[i]=w[i*k%9];b[i]=w[(9-i)*k%9];}
 if(a[1]+a[4]+a[7]==a[2]+a[5]+a[8])return min(a,b);
 return a;
}
set<W> single,shared_words;
void project(const W& a,const W& b,bool extended){
 bool ok[2]={true,true};
 W x[2]={a,b};
 for(int j=0;j<2;++j){
    for(int i:x[j])if(i%3==0&&(!extended||abs(i)!=9))ok[j]=false;
    W w=x[j];
    x[j]=min(w,min(rotate(w,4),rotate(w,7)));
    if(ok[j])single.insert(x[j]);
 }
 if(ok[0]&&ok[1])for(auto& w:x)shared_words.insert(w);
}
int main(int argc,char**argv){
 bool extended=argc==3&&string(argv[2])=="exceptions";
 assert(argc==2||extended||(argc==3&&string(argv[2])=="single"));
 for(int i=1;i<37;++i)for(int j=1;j<37;++j)if(i*j%37==1)inv[i]=j;
 int p=atoi(argv[1]);
 auto x=rows(p,false),y=rows(668-p,true);
 for(size_t i=0,j=0;i<x.size()&&j<y.size();){
    if(x[i]<y[j]){++i;continue;}
    if(y[j]<x[i]){++j;continue;}
    size_t u=i,v=j;
    while(u<x.size()&&x[u].key==x[i].key)++u;
    while(v<y.size()&&y[v].key==y[j].key)++v;
    for(size_t k=i;k<u;k++)for(size_t l=j;l<v;l++){
       W a=x[k].x,b=y[l].x;
       auto pair=make_pair(a,b);
       ++dihedral;
       if(pair>make_pair(rotate(a,4),rotate(b,4))||pair>make_pair(rotate(a,7),rotate(b,7)))continue;
       if(argc==3)project(a,b,extended);else test_pair(a,b);
    }
    i=u;j=v;
 }
 if(argc==3){
    for(auto w:single){
       cout<<"word "<<shared_words.count(w);
       for(int i:w)cout<<' '<<i;
       cout<<"\n";
    }
    return 0;
 }
 cout<<"total "<<p<<' '<<dihedral<<' '<<groups<<' '<<hits<<"\n";
 assert(hits<=10000);
}
