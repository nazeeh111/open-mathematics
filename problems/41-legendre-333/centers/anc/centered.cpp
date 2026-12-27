// Cyclic order-three rows having the powers of cubic character sums.
// This tests all lags (s,d) for s=0,3 before translating the six blocks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using H=uint64_t;
using V=array<int,6>;
using W=array<int,37>;
using F=array<int,9>;
using Mask=array<unsigned char,9>;
using Bucket=map<V,vector<Mask>>;
constexpr int sums[]={1,7,11,13};
constexpr F tests[2][2]={
 {{7,7,-11,7,-1,-1,1,-7,-1},{7,7,1,-1,-13,1,-1,1,-1}},
 {{7,7,-11,-1,-7,7,-1,1,-1},{7,1,1,7,-1,-1,1,-13,-1}}
};
int p2[37],ind[37],Q[37],codes[160],delta[13];
W rows[160];
V vals[32];
vector<int> typ[4],member[32];
int N,R;
int inv[160];
H edge[160][160],tgt;
int crossrow[160][160][13];
H mix(H x){
 x+=0x9e3779b97f4a7c15ULL;
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}
int cr(const W& a,const W& b,int d){
 int f=0;
 for(int j=0;j<37;++j) f+=a[j]*b[(j+d)%37];
 return f;
}
V sig(const W& a){
 V v;
 for(int k=0;k<6;++k)v[k]=(cr(a,a,p2[k])-1)/4;
 return v;
}
void setup(int seed){
 ind[0]=12;
 for(int k=0,x=1;k<36;++k,x=x*2%37){
    p2[k]=x;Q[x]=k%2?-1:1;ind[x]=k%12;
 }
 map<int,set<V>> keys;
 for(int a=0;a<37;++a)for(int b:{-1,1})for(int f:{-1,1}){
    W w;int s=0;
    for(int j=0;j<37;++j){
        int q=Q[(j*j*j+a)%37];
        w[j]=q?b*q:f;s+=w[j];
    }
    if(s>0)keys[s].insert(sig(w));
 }
 assert(keys.size()==4);
 for(int i=0;i<4;++i){
    int sum=sums[i];
    for(V v:keys.at(sum)){
        vals[N]=v;typ[i].push_back(N++);
    }
    assert(typ[i].size()==(i?6:8));
    for(int x=0;x<8192;++x){
        W w;int t=0;
        for(int j=0;j<37;++j){w[j]=(x>>ind[j]&1)*2-1;t+=w[j];}
        if(t!=sum)continue;
        V u=sig(w);
        for(int g:typ[i])if(vals[g]==u){
           assert(R+2<=160);member[g].push_back(R);
           rows[R]=w;codes[R++]=x;
           for(int& e:w)e=-e;
           rows[R]=w;codes[R++]=8191^x;
        }
    }
 }
 assert(R==2*(14+24+24+12));
 int base=member[typ[3][0]][0];
 set<W> all;
 for(int m=1;m<37;++m){
    W q;for(int j=0;j<37;++j)q[j]=rows[base][m*j%37];all.insert(q);
 }
 assert(all.size()==12);
 for(int g:typ[3])for(int w:member[g])assert(all.count(rows[w]));
 for(int g=0;g<N;++g)assert(!member[g].empty()&&member[g].size()<=4);
 for(int i=0;i<R;++i){
    W w;for(int j=0;j<37;++j)w[j]=rows[i][(37-j)%37];
    int x=find(rows,rows+R,w)-rows;
    assert(x<R&&sig(rows[x])==sig(rows[i]));inv[i]=x;
 }
 H weight[13];
 for(int k=0;k<13;++k){
    weight[k]=mix(13*H(seed)+k);tgt-=2*weight[k];delta[k]=k?p2[k-1]:0;
 }
 for(int i=0;i<R;++i)for(int j=0;j<R;++j)for(int k=0;k<13;++k){
    int c=cr(rows[i],rows[j],delta[k]);crossrow[i][j][k]=c;edge[i][j]+=weight[k]*c;
 }
}
using M=vector<int>;
using Join=map<Mask,set<Mask>>;
V diff(V a,V b){for(int j=0;j<6;++j)a[j]-=b[j];return a;}
void subsets(const M& u,int n,int i,M& a,M& b,map<M,M>& obj){
 if(i==(int)u.size()){obj[a]=b;return;}
 if((int)a.size()<n){a.push_back(u[i]);subsets(u,n,i+1,a,b,obj);a.pop_back();}
 if((int)b.size()<(int)u.size()-n){b.push_back(u[i]);subsets(u,n,i+1,a,b,obj);b.pop_back();}
}
map<M,M> split(const M& u,int n){map<M,M> o;M a,b;subsets(u,n,0,a,b,o);return o;}
void choices(const M& g,int i,int n,M& a,V need,map<V,vector<M>>& obj){
 if(n==0){obj[need].push_back(a);return;}
 for(int j=i;j<(int)g.size();++j){a.push_back(g[j]);choices(g,j,n-1,a,diff(need,vals[g[j]]),obj);a.pop_back();}
}
Mask join(const M& a,const M& b,int g){
 assert(a.size()+b.size()==8);Mask u{};
 copy(a.begin(),a.end(),u.begin());copy(b.begin(),b.end(),u.begin()+a.size());u[8]=g;return u;
}
Join plan(){
 Join work;
 map<V,vector<M>> x,y;M a;
 choices(typ[0],0,10,a,{-5,-5,-5,-5,-5,-5},x);choices(typ[1],0,6,a,{},y);
 int hits=0,links=0,d=typ[3][0];
 for(auto& p:y)for(int c:typ[2]){
   V v=diff({},diff(diff(p.first,vals[c]),vals[d]));
   auto h=x.find(v);if(h==x.end())continue;
   for(auto& u:h->second)for(auto& w:p.second){
     ++hits;auto l=split(u,4),r=split(w,4);
     for(auto& i:l)for(auto& j:r){
        bool fresh=work[join(i.first,j.first,c)].insert(join(i.second,j.second,d)).second;
        assert(fresh);++links;
     }
   }
 }
 cerr<<"plan "<<work.size()<<' '<<links<<' '<<hits<<"\n";assert(hits==86&&links==28836);return work;
}
H ways(Mask m,int side){
 H n=1;int r=0,f=side?6:4;
 for(int j=0;j<9;++j){
    if(j==0||m[j]!=m[j-1])r=0;
    n=n*(j<8?j+1-(j<f?0:f):1)/++r;
    n*=j==8&&side?1:member[m[j]].size();
 }
 return n;
}
struct Term {H s;int a,b,c,m;};
int group(Term* dest,const int* m,int t,int side,int flip){
 int loc[3][4],end[3];
 for(int h=0;h<3;++h){
    int id=m[t+3*h],g=id/2;
    end[h]=side&&g>=typ[3][0]?1:member[g].size();
    for(int j=0;j<end[h];++j)loc[h][j]=member[g][j]+(id&1);
 }
 int n=0;
 for(int i=0;i<end[0];++i)for(int j=0;j<end[1];++j)
 for(int k=0;k<end[2];++k){
    int p=loc[0][i],q=loc[1][j],r=loc[2][k];
    int wt=1;
    if(flip>=0){
       int tr[3]={p,q,r};
       int a=tr[(flip+1)%3],b=inv[tr[(flip+2)%3]],c=tr[flip];
       if(a>b||(a==b&&c>inv[c]))continue;
       wt=1+(a<b||c<inv[c]);
    }
    dest[n++]={edge[p][q]+edge[q][r]+edge[r][p],p,q,r,wt};
 }
 return n;
}
// Order the positions by absolute row sum.
struct Loc {int order[9],neg[9],t,flip[3];};
Loc pos(int k,int side){
 Loc p{};p.t=side?6:4;int f=0;
 for(int s:sums)for(int i=0;i<9;i++)if(abs(tests[k][side][i])==s){
   p.order[f++]=i;p.neg[i]=tests[k][side][i]<0;
 }
 assert(f==9);
 for(int t=0;t<3;++t){
    p.flip[t]=-1;
    for(int i=0;i<3;++i)if(tests[k][side][t+3*((i+1)%3)]==tests[k][side][t+3*((i+2)%3)]){
       assert(p.flip[t]==-1);
       for(int r=t;r<9;r+=3)assert(abs(tests[k][side][r])!=13);
       p.flip[t]=i;
    }
 }
 return p;
}
template<class Emit> H visit(Mask m,Loc l,int side,Emit emit){
 Term u[64],v[64],w[64];
 int a[9];H count=0;
 auto mid=m.begin()+l.t,end=m.begin()+8;
 do{
    do{
       for(int i=0;i<9;++i)a[l.order[i]]=2*m[i]+l.neg[l.order[i]];
       int x=group(u,a,0,side,l.flip[0]),y=group(v,a,1,side,l.flip[1]),z=group(w,a,2,side,l.flip[2]);
       for(int i=0;i<x;++i)for(int j=0;j<y;++j){
          H h=u[i].s+v[j].s;
          for(int k=0;k<z;++k)emit(h+w[k].s,u[i],v[j],w[k]);
       }
       int l0=0,l1=0,l2=0;
       for(int i=0;i<x;++i)l0+=u[i].m;
       for(int i=0;i<y;++i)l1+=v[i].m;
       for(int i=0;i<z;++i)l2+=w[i].m;
       count+=l0*l1*l2;
    }while(next_permutation(mid,end));
 }while(next_permutation(m.begin(),mid));
 assert(count==ways(m,side));return count;
}
Mask unpack(const Term& x,const Term& y,const Term& z){
 F a={x.a,y.a,z.a,x.b,y.b,z.b,x.c,y.c,z.c};Mask m;copy(a.begin(),a.end(),m.begin());return m;
}
H countL,countR,hashhits,exacthits;
vector<Mask> restore(Mask m,int k,int side){
 auto l=pos(k,side);set<Mask> out={m};
 for(int t=0;t<3;++t)if(l.flip[t]>=0){
    auto prior=out;
    for(auto w:prior){
       Mask v=w;
       for(int r=0;r<3;++r)v[t+3*r]=inv[w[t+3*((2*l.flip[t]-r+3)%3)]];
       out.insert(v);
    }
 }
 return {out.begin(),out.end()};
}
void both(Mask a,Mask b){
 for(int d=0;d<37;++d){
   int s=0,t=0;
   for(int r=0;r<9;++r){
     int k=(r+3)%9;
     s+=cr(rows[a[r]],rows[a[k]],d)+cr(rows[b[r]],rows[b[k]],d);
     t+=cr(rows[a[r]],rows[a[r]],d)+cr(rows[b[r]],rows[b[r]],d);
   }
   assert(t==(d?-2:666));if(s!=-2)return;
 }
 ++exacthits;cout<<"match";for(auto m:{a,b})for(int r:m)cout<<' '<<codes[r];cout<<"\n";
}
struct Entry {H h;int next;Mask word;};
void trial(int k,const Mask& a,const set<Mask>& b){
 H n=0;
 for(auto m:b)n+=ways(m,1);
 n=(n+3)/4;
 vector<Entry> records;records.reserve(n);
 vector<H> bits;int t=64;while(t<16*(int)n)t*=2;
 bits.resize(t/64);
 auto flag=[&](H h)->H&{return bits[((h>>2)&(t-1))>>6];};
 int s=1;while(s<2*(int)n)s*=2;
 vector<int> head(s,-1);
 for(auto m:b)countR+=visit(m,pos(k,1),1,[&](H h,const Term& x,const Term& y,const Term& z){
    H val=tgt-h;flag(val)|=H(1)<<((val>>2)&63);
    int& u=head[(val>>22)&(s-1)];records.push_back({tgt-h,u,unpack(x,y,z)});u=records.size()-1;
 });

 countL+=visit(a,pos(k,0),0,[&](H h,const Term& x,const Term& y,const Term& z){
    if((flag(h)>>((h>>2)&63)&1)==0)return;
    for(int i=head[(h>>22)&(s-1)];i>=0;i=records[i].next)
       if(records[i].h==h){
          ++hashhits;
          for(auto a:restore(unpack(x,y,z),k,0))
          for(auto b:restore(records[i].word,k,1))both(a,b);
       }
 });
}
int main(int argc,char**argv){
 assert(argc==5);
 int k=atoi(argv[1]),start=atoi(argv[2]),stop=atoi(argv[3]),seed=atoi(argv[4]);
 assert(k==0||k==1);setup(seed);auto q=plan();
 int j=0;H l=0,r=0,maxr=0,wl=0,wr=0;
 for(auto& e:q){
   H x=ways(e.first,0),y=0;
   for(auto m:e.second)y+=ways(m,1);
   l+=x;r+=y;maxr=max(maxr,y);
   if(start<=j&&j<stop){trial(k,e.first,e.second);wl+=x;wr+=y;}
   ++j;
 }
 assert(countL==wl&&countR==wr);
 cerr<<"all "<<j<<' '<<l<<' '<<r<<' '<<maxr<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
 cout<<"done "<<k<<' '<<start<<' '<<stop<<' '<<wl<<' '<<wr<<' '<<hashhits<<' '<<exacthits<<"\n";
}
