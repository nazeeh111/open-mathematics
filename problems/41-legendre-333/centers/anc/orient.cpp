// Lift the congruence C(10d)=C(d) mod 16 on all nine rows.
// First use four linear and four quadratic moments, then eight
// equations on the centered third and fifth moments, including
// both orientations of each of the exceptional rows.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,9>;
using V=array<int,4>;
using Z=array<int,18>;
int md(int x){int v=x%37;return v>=0?v:v+37;}
int inv[37],roots[9],small[37],dirs[72][18];
int at(int i){int a=i%37;return min(a,37-a)-1;}
struct Row{
   U mask;
   int c,e;
};
struct Defect{
   int sum,b,d,a1,a2,b1,b2;
   vector<Row> words;
   U recover(int x,int y,int sign){
      int c=md(x*a1+y*a2),e=md(x*b1+y*b2);
      for(auto r:words)if(r.c==c&&r.e==e)return sign>0?r.mask:((U(1)<<37)-1)^r.mask;
      abort();
   }
   void set(){
      int t=int(words.size());assert(t==2||t==4);
      sort(words.begin(),words.end(),[](Row a,Row b){return make_pair(a.c,a.e)<make_pair(b.c,b.e);});
      auto u=words[0];Row v{0,0,0};
      if(t==4)for(auto w:words)if(md(w.c+u.c)||md(w.e+u.e)){
          if(u.c!=w.c||u.e!=w.e){v=w;break;}
      }
      a1=t==2?u.c:md(19*(u.c+v.c));a2=t==2?0:md(19*(u.c-v.c));
      b1=t==2?u.e:md(19*(u.e+v.e));b2=t==2?0:md(19*(u.e-v.e));
      std::set<U> all;
      for(int i:{1,36})for(int j:{1,36})all.insert(recover(i,j,1));
      assert(all.size()==words.size());
   }
};
Defect types[72];
void load(const char* name){
    for(int i=1;i<=36;++i){
       if(i<=18)small[i*i%37]=i;
       for(int j=1;j<=36;++j)if(i*j%37==1)inv[i]=j;
    }
    roots[0]=1;for(int i=1;i<9;++i)roots[i]=roots[i-1]*16%37;
    map<Z,int> all;
    ifstream s(name);string token;
    while(s>>token){
       if(token!="partial"){string t;getline(s,t);continue;}
       U w;Z v,t;s>>w;for(int& x:v)s>>x;assert(s);
       W m{};
       for(int j=0;j<37;++j){
          int u=1-2*int(w>>j&1);
          for(int i=0;i<=5;++i){m[i]+=u;u=md(u*j);}
       }
       for(int& x:m)x=md(x);
       assert(m[1]==0&&(m[0]==1||m[0]==9));
       for(int i=0;i<18;++i)t[i]=(v[i]-v[at(10*(i+1))])/4;
       auto [p,ok]=all.emplace(t,int(all.size()));
       int k=p->second;assert(k<72);auto& a=types[k];
       if(ok){a.sum=m[0];a.b=m[2];a.d=m[4];}
       assert(a.sum==m[0]&&a.b==m[2]&&a.d==m[4]);
       a.words.push_back({w,m[3],m[5]});
    }
    assert(all.size()==72);
    for(const auto& [t,i]:all){
       types[i].set();
       for(int j=0,u=1;j<18;++j,u=u*2%37){
          Z v;for(int d=0;d<18;++d)v[d]=t[at((1+d)*u)];
          dirs[i][j]=all.at(v);
       }
    }
}
struct Pattern{
  int k,count9,stab;
  vector<int> a,b,turn;
};
vector<Pattern> read(const char* name,int kgoal,int bgoal){
 ifstream s(name);string token;vector<Pattern> list;
 while(s>>token){
    if(token!="shape"){string t;getline(s,t);continue;}
    Pattern p{};s>>p.k>>p.count9>>p.stab;
    vector<int> label;
    for(int j=0;j<p.k;j++){
       int a;s>>a;assert(s&&a>=0&&a<72);
       label.push_back(a);
       (types[a].sum==9?p.b:p.a).push_back(a);
    }
    if(p.k!=kgoal||p.count9!=bgoal)continue;
    assert(int(p.b.size())==bgoal&&is_sorted(label.begin(),label.end()));
    for(int j=0;j<18;++j){
       vector<int> y;for(int a:label)y.push_back(dirs[a][j]);
       sort(y.begin(),y.end());if(y==label)p.turn.push_back(j);
    }
    assert(int(p.turn.size())==p.stab);list.push_back(p);
 }
 assert(!list.empty());return list;
}
int eval(W x,int k){
  int v=0;for(int i=0;i<9;++i)v+=x[i]*roots[i*k%9];return md(v);
}
struct Entry{int n,w;V c;int next;};
vector<Entry> slots;
int head[52061];
int position(V y,int& m){
 int v=0;m=0;
 for(int j:y){
    if(!m){m=j;v=(m!=0);}
    else v=37*v+j*inv[m]%37;
 }
 if(m){
    // The first nonzero position determines the length of the suffix.
    if(v>=50653)return v-50653+1407;
    if(v>=1369)return v-1369+38;
    if(v>=37)return v-37+1;
    return 0;
 }
 return 52060;
}
struct Domain{
 W f[4];
 int q[4][4][4]{};
 void build(W s,int n){
    for(int h=0;h<4;++h)for(int j=0;j<4;++j)for(int k=j;k<4;++k){
       int u=0;
       for(int i=0;i<9;++i){
          int t=(i+1+h)%9;
          u+=s[i]*s[t]*(f[j][i]-f[j][t])*(f[k][i]-f[k][t]);
       }
       q[h][j][k]=md(u*(1+(j!=k)));
    }
    auto add=[&](V a){
       V b{};
       for(int h=0;h<4;++h){
          int x=0;
          for(int j=0;j<4;++j)for(int k=j;k<4;++k)x+=a[j]*a[k]*q[h][j][k];
          b[h]=x%37;
       }
       int m;int pos=position(b,m);
       slots.push_back({n,m,a,head[pos]});head[pos]=int(slots.size())-1;
    };
    for(int i=0;i<2;++i)for(int j=0;j<(i?37:2);++j)for(int k=0;k<(i||j?37:2);++k){
       if(!(i||j||k))add({0,0,0,1});
       else for(int l=0;l<37;++l)add({i,j,k,l});
    }
 }
 W recover(V u,int mult)const{
    W c{};
    for(int i=0;i<9;++i){
       int t=0;for(int j=0;j<4;++j)t+=f[j][i]*u[j];
       c[i]=md(t*mult);
    }
    return c;
 }
};
struct Count{
 U masks=0,placements=0,raw=0,joins=0,zero=0,consistent=0,probes=0,hits=0,wide=0;
 U rank[9]{};
 void show(int id){
   cout<<"count "<<id;
   for(U x:{masks,placements,raw,joins,zero,consistent,probes,hits,wide})cout<<' '<<x;
   for(U x:rank)cout<<' '<<x;
   cout<<endl;
 }
};
using Line=array<int,19>;
struct Third{
 Line L[8]{};
 int n=9,rank=0,nf=0,ord=0;
 W extra{},s{},c{},choice{};
 Z val{},freepos{},piv{},check{};
 Count* stats;
 int id;
 void report(){
    ++stats->hits;
    cout<<"candidate "<<id;
    for(int j:c)cout<<' '<<j;
    for(int i=0;i<9;++i){
       if(choice[i]<0)cout<<' '<<val[i];
       else{
          auto& t=types[choice[i]];
          int b=extra[i]<0?1:val[extra[i]];
          U v=t.recover(val[i],b,s[i]>0?1:-1);
          cout<<' '<<v+37;
       }
    }
    cout<<'\n';
 }
 void test(){
    ++stats->probes;
    for(int j=0;j<rank;++j){
       int i=check[j];
       int v=L[i][18];
       for(int k=0;k<nf;++k)v+=L[i][freepos[k]]*val[freepos[k]];
       int h=piv[i],p=md(-v);
       if((h>=9||choice[h]>=0)&&p!=1&&p!=36)return;
       val[h]=p;
    }
    report();
 }
 void descend(int i){
    if(i==nf){test();return;}
    int t=freepos[i];
    if(t<9&&choice[t]<0){
        for(int k=0;k<37;++k){val[t]=k;descend(i+1);}
    }else{
        val[t]=1;descend(i+1);val[t]=36;descend(i+1);
    }
 }
 void reduce(int t){
    int u=rank;
    while(u<8&&!L[u][t])++u;
    if(u==8){freepos[nf++]=t;return;}
    if(u!=rank)swap(L[u],L[rank]);
    int v=inv[L[rank][t]];
    for(int k=0;k<19;++k)L[rank][k]=L[rank][k]*v%37;
    for(int i=0;i<8;++i)if(i!=rank&&L[i][t]){
       int q=37-L[i][t];
       for(int k=0;k<19;++k)L[i][k]=(L[i][k]+q*L[rank][k])%37;
    }
    piv[rank++]=t;
 }
 void solve(int j,W x,W a,W labels,W b,W d,Count& total){
    id=j;stats=&total;++total.joins;s=x;c=a;choice=labels;
    if(a==W{})++total.zero;
    for(int i=0;i<9;++i)extra[i]=choice[i]>=0&&types[choice[i]].words.size()==4?n++:-1;
    for(int h=0;h<4;++h){
       auto& l=L[2*h];auto& m=L[2*h+1];
       W p{},q{},r{};
       for(int i=0;i<9;++i){
          int j=(i+h+1)%9;
          int u=md(c[j]-c[i]),v=u*u%37;
          int w=s[i]*s[j],t=s[i]*b[j]+b[i]*s[j],g=s[i]*d[j]+d[i]*s[j]+6*b[i]*b[j];
          l[18]+=v*(w*v+6*t)+g;
          m[18]+=u*(w*v*v+10*t*v+5*g);
          p[j]+=4*u*s[i];p[i]-=4*u*s[j];
          q[j]+=10*(v*s[i]+b[i]);q[i]-=10*(v*s[j]+b[j]);
          r[j]+=s[i];r[i]-=s[j];
       }
       for(int i=0;i<9;++i){
          if(choice[i]<0){l[i]=p[i];m[i]=q[i];continue;}
          auto& t=types[choice[i]];
          int z=s[i]>0?1:-1;
          l[i]=z*p[i]*t.a1;m[i]=z*(q[i]*t.a1+r[i]*t.b1);
          int h=extra[i];
          if(h>=0){l[h]=z*p[i]*t.a2;m[h]=z*(q[i]*t.a2+r[i]*t.b2);}
       }
       for(auto& v:l)v=md(v);
       for(auto& v:m)v=md(v);
    }
    for(int i=0;i<9;++i)if(choice[i]<0)reduce(i);
    int initial_rank=rank;ord=nf;
    for(int i=0;i<9;++i)if(choice[i]>=0)reduce(i);
    for(int i=9;i<n;++i)reduce(i);
    assert(nf+rank==n);
    for(int i=rank;i<8;++i)if(L[i][18])return;
    ++total.consistent;++total.rank[rank];
    for(int i=0;i<rank;++i)check[i]=(i+initial_rank)%rank;
    U size=U(1)<<(nf-ord);
    for(int i=0;i<ord;++i)size*=37;
    if(size>5000000){
       ++stats->wide;cout<<"wide "<<j<<' '<<size;
       for(W w:{labels,a})for(int i:w)cout<<' '<<i;
       cout<<"\n";return;
    }
    descend(0);
 }
};
struct Profile{
 Domain space[2];int parts=0,id;
 W s,x,b,d;
 int coeff[4][9]{};
 Count count;
 void make(int j){
    id=j;
    fill(head,head+52061,-1);slots.clear();slots.reserve(104120);
    for(int h=0;h<4;++h)for(int i=0;i<9;++i)
       coeff[h][i]=md(-s[(i+h+1)%9]-s[(i+8-h)%9]);
    build(1,0,-1);
    assert(parts<=2&&int(slots.size())==52060*parts);
 }
 W f[4];
 void build(int t,int n,int omitted){
    if(t==5){
       auto& u=space[parts];
       for(int i=0;i<4;++i)u.f[i]=f[i];
       u.build(s,parts++);
       // In the second branch the free reciprocal component must be nonzero.
       if(omitted>=0){
          assert(parts==2);
          // Remove the duplicate subspace by rebuilding the affected heads.
          fill(head,head+52061,-1);
          for(size_t j=0;j<slots.size();++j){
             auto& v=slots[j];
             if(v.n&&v.c[omitted]==0)continue;
             V y{};
             for(int g=0;g<4;++g)for(int i=0;i<4;++i)for(int k=i;k<4;++k)
                y[g]+=space[v.n].q[g][i][k]*v.c[i]*v.c[k];
             for(int& a:y)a=md(a);
             int m;int pos=position(y,m);assert(m==v.w);v.next=head[pos];head[pos]=int(j);
          }
       }
       return;
    }
    int a=eval(s,t),v=eval(s,9-t);
    auto next=[&](int r,int g,int k){
       for(int i=0;i<9;++i)f[t-1][i]=md((r*(roots[(9-t)*i%9]-1)+g*(roots[t*i%9]-1))*inv[md(s[i])]);
       build(t+1,n+(!a&&!v),k);
    };
    if(a||v)next(a,v,omitted);
    else{assert(!n);next(1,0,-1);next(0,1,t-1);}
 }
 void apply(W z){
    Third u{};
    u.solve(id,s,z,x,b,d,count);
 }
 void find(){
    V y{};int q=1;
    for(int i=0;i<9;++i)if(x[i]>=0){
       auto& t=types[x[i]];int sign=s[i]>0?1:-1;
       assert(abs(s[i])==t.sum);
       b[i]=sign*t.b;d[i]=sign*t.d;q*=int(t.words.size());
       for(int j=0;j<4;++j)y[j]+=b[i]*coeff[j][i];
    }else b[i]=d[i]=0;
    ++count.placements;count.raw+=q;
    for(int& a:y)a=md(a);
    int m,pos=position(y,m);
    if(!m)apply({});
    for(int i=head[pos];i!=-1;i=slots[i].next){
       auto& t=slots[i];int u=m?small[m*inv[t.w]%37]:1;
       if(!u)continue;
       if(m)apply(space[t.n].recover(t.c,u));
       else for(int j=1;j<=18;++j)apply(space[t.n].recover(t.c,j));
    }
 }
 void run(const vector<Pattern>& patterns,int lo,int hi){
    int ordinal=0;
    for(auto& p:patterns){
       if(ordinal<lo||ordinal>=hi){++ordinal;continue;}
       ++ordinal;
       for(int mask=1;mask<512;++mask){
          if(__builtin_popcount(mask)!=p.k)continue;
          W a{},z{};int na=0,nz=0;bool ok=true;
          for(int j=0;j<9;++j){
             int y=abs(s[j]);
             if(mask>>j&1){
                if(y==1)a[na++]=j;
                else if(y==9)z[nz++]=j;
                else ok=false;
             }else if(y==9)ok=false;
          }
          if(!ok||p.count9!=nz)continue;
          ++count.masks;
          x.fill(-1);
          auto u=p.a,v=p.b;
          do{
             for(int i=0;i<na;++i)x[a[i]]=u[i];
             do{
                for(int i=0;i<nz;++i)x[z[i]]=v[i];
                int j=na?u[0]:v[0];
                bool keep=true;
                for(int r:p.turn)if(dirs[j][r]<j){keep=false;break;}
                if(keep)find();
             }while(next_permutation(v.begin(),v.end()));
          }while(next_permutation(u.begin(),u.end()));
       }
    }
 }
};
int main(int argc,char**argv){
 assert(argc==9);
 int k=atoi(argv[1]),b=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]),l=atoi(argv[5]),r=atoi(argv[6]);
 load(argv[7]);auto patterns=read(argv[8],k,b);
 string tag;int flag,n=0,total=0;
 assert(l>=0&&r>l&&r<=int(patterns.size()));
 while(cin>>tag){
    Profile a{};cin>>flag;assert(tag=="word");
    for(int& h:a.s)cin>>h;
    assert(cin);int p=0,q=0;
    for(int h:a.s){p+=abs(h)==1;q+=abs(h)==9;}
    if(q!=b||p<k-b)continue;
    int j=total++;if(j<lo||j>=hi)continue;
    a.make(j);a.run(patterns,l,r);a.count.show(j);++n;
 }
 cout<<"done "<<k<<' '<<b<<' '<<lo<<' '<<hi<<' '<<l<<' '<<r<<' '<<total<<' '<<n<<' '<<patterns.size()<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
