// All 18 rows, up to two centers in each word.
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
int inv[37],dirs[72][18];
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
       for(int j=1;j<=36;++j)if(i*j%37==1)inv[i]=j;
    }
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

struct Info{V l,q;};
Info info(const Z& p,int o,int mask){
    Info a{};
    auto c=[mask](int i){return (mask<<1)>>i&1;};
    for(int i=0;i<9;++i)for(int h=0;h<4;++h){
        int j=(i+h+1)%9,k=c(j)-c(i),v=p[o+i]*p[o+j];
        a.l[h]+=v*k;a.q[h]+=v*k*k;
    }
    for(auto t:{&a.l,&a.q})for(auto& x:*t)x=md(x);
    return a;
}
struct Line{int a,b,d,m;};
struct Stat{
   U words=0,lines=0,perm=0,hit=0,zero=0;
   void show(int k,int b)const{
      cout<<"total "<<k<<' '<<b<<' '<<words<<' '<<lines<<' '<<perm<<' '<<hit<<' '<<zero<<endl;
   }
};
struct Solve{
   int id;
   Z s;
   vector<int> one,nine;
   V entry[18][72];
   map<int,vector<Line>> goal;
   int singles=0;
   static int code(V v){int a=0;for(int i:v)a=37*a+md(i);return a;}
   void build(){
      for(int i=0;i<18;++i){
         if(abs(s[i])==9)nine.push_back(i);
         if(abs(s[i])==1)one.push_back(i);
         for(int k=0;k<72;++k)for(int r=0;r<4;++r){
             int h=9*(i/9);
             entry[i][k][r]=md((s[i]>0?1:-1)*types[k].b*(s[h+(i+1+r)%9]+s[h+(i+8-r)%9]));
         }
      }
      Info u[256],v[256];
      for(int m=0;m<256;++m){u[m]=info(s,0,m);v[m]=info(s,9,m);}
      goal[0].push_back({0,0,0,0});
      for(int a=0;a<256;++a)for(int b=0;b<256;++b)if(a||b){
          int d=0;
          bool skip=false;
          for(int r=0;r<4;++r){
             int l=u[a].l[r],m=v[b].l[r];
             if((!l)!=(!m)){skip=true;break;}
             if(l)d=md(-l*inv[m]);
          }
          if(skip)continue;
          for(int e=d?d:1;e<=(d?d:(a&&b)?36:1);++e){
             bool ok=true;V q;
             for(int r=0;r<4;++r){
                 if(md(u[a].l[r]+e*v[b].l[r])){ok=false;break;}
                 q[r]=md(-u[a].q[r]-e*e*v[b].q[r]);
             }
             if(!ok)continue;
             ++singles;
             for(int m=1;m<=18;++m){
                V y=q;for(auto& z:y)z=md(z*m*m);
                goal[code(y)].push_back({a,b,e,m});
             }
          }
      }
   }
   Z labels;
   V y{};
   Stat *t;
   void emit(){
       ++t->perm;
       auto hit=goal.find(code(y));if(hit==goal.end())return;
       for(auto q:hit->second){
           ++t->hit;t->zero+=!q.m;
           cout<<"hit "<<id<<' '<<q.a<<' '<<q.b<<' '<<q.d<<' '<<q.m;
           for(int a:labels)cout<<' '<<a;cout<<"\n";
       }
   }
   void permutations(int i,vector<int>& index,vector<int>& a,bool start,vector<int>& turn){
       if(i==int(a.size())){emit();return;}
       for(int j=i;j<int(a.size());++j){
          bool ok=true;for(int f=i;f<j;++f)if(a[f]==a[j])ok=false;
          int k=a[j],b=index[i];if(!ok)continue;
          if(start){for(int h:turn)if(dirs[k][h]<k)ok=false;if(!ok)continue;}
          if(types[k].sum!=abs(s[b]))continue;
          labels[b]=k;
          for(int q=0;q<4;++q)y[q]+=entry[b][k][q];
          swap(a[i],a[j]);permutations(i+1,index,a,false,turn);swap(a[i],a[j]);
          for(int q=0;q<4;++q)y[q]-=entry[b][k][q];
          labels[b]=-1;
       }
   }
   void run(vector<Pattern>& pats,Stat& st){
      int k=pats[0].k,b=pats[0].count9;
      if(int(nine.size())!=b||int(one.size())<k-b)return;
      t=&st;++st.words;st.lines+=singles;
      labels.fill(-1);
      for(int mask=0;mask<(1<<one.size());++mask)if(__builtin_popcount(mask)==k-b){
         vector<int> index;for(int i=0;i<int(one.size());++i)if((mask>>i)&1)index.push_back(one[i]);
         index.insert(index.end(),nine.begin(),nine.end());
         for(auto& p:pats){
             vector<int> order=p.a;order.insert(order.end(),p.b.begin(),p.b.end());
             permutations(0,index,order,true,p.turn);
         }
      }
   }
};
int centers(int argc,char**argv){
    assert(argc==3);
    load(argv[1]);
    map<pair<int,int>,vector<Pattern>> pats;
    map<pair<int,int>,Stat> stat;
    for(int k=3;k<=6;++k)for(int b=0;b<=k;b+=3)if(b||k%3==0)pats[{k,b}]=read(argv[2],k,b);
    int id=0,p,o,b;
    while(cin>>p>>o>>b){
        Solve z{};z.id=id++;
        for(int& x:z.s)cin>>x;assert(cin);z.build();
        for(auto& h:pats)z.run(h.second,stat[h.first]);
    }
    for(auto [k,h]:stat)h.show(k.first,k.second);
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
   return 0;
}
using Power=array<int,37>;
constexpr U full=(U(1)<<37)-1;
Power fact{};
using Poly=array<int,37>;
struct Item{
    U bits;
    Poly p{};
    int s;
    explicit Item(U v):bits(v){
       s=37-2*__builtin_popcountll(v);
       for(int j=0;j<37;++j){
           int u=(v>>j&1)?-1:1;
           for(int t=0;t<37;++t){p[t]+=u;u=md(j*u);}
       }
       for(int t=0;t<37;++t)p[t]=md(p[t]*inv[fact[t]]);
       assert(!p[1]);
    }
};
struct Node {
   int count=0;
   int row=-1;
   int child[37]{};
   vector<int> next;
};
vector<Node> nodes;
vector<Item> catalog;
int root[75];
map<U,int> extra;
void prepare(){
   fact[0]=1;for(int i=1;i<37;++i)fact[i]=md(i*fact[i-1]);
   nodes.emplace_back();
   for(auto& r:root){r=int(nodes.size());nodes.emplace_back();}
   for(int a=0;a<(1<<13);++a){
       U b=a&1;
       for(int i=0;i<12;++i)if((a>>(i+1))&1){
           int j=1;for(int k=0;k<i;++k)j=2*j%37;
           for(int k=0;k<3;++k){b|=1ULL<<j;j=j*10%37;}
       }
       Item v(b);
       int i=root[v.s+37],k=int(catalog.size());catalog.push_back(v);
       if(abs(v.s)>21)continue;
       for(int j=0;j<37;++j)if(j%3)assert(!v.p[j]);
       for(int t=0;t<=11;++t){
           ++nodes[i].count;nodes[i].row=k;
           if(t==11)break;
           int q=v.p[3*t+3];
           if(!nodes[i].child[q]){
              int j=int(nodes.size());nodes[i].child[q]=j;
              nodes[i].next.push_back(q);nodes.emplace_back();
           }
           i=nodes[i].child[q];
       }
       assert(nodes[i].count==1);
   }
   for(auto& a:types)for(auto& w:a.words)for(U b:{w.mask,w.mask^full}){
       extra[b]=int(catalog.size());catalog.emplace_back(b);
   }
   assert(extra.size()==360);
}
int shift(int i,int r){return i/9*9+(i+r)%9;}
struct Step {
   int t,n=0,rank=0,nfree=0;
   Z rv{},qv{};
   int piv[18]{},rest[18]{};
   int a[18][36]{};
   void build(int e,const Z& sum,const Z& centers,const Z& m2,const Z& m4,const Z& label,bool same){
       t=3*e;
       for(int h:{0,1,2,4}){
          if(h==4&&(!same||t+4>35))continue;
          for(int r=h==4?1:(t+h)%2;r<5;++r){
             assert(n<18);
             rv[n]=r;qv[n]=t+h;
             for(int i=0;i<18;++i){
                int j=shift(i,r),v=md(centers[j]-centers[i]);
                auto term=[&](int k){
                   if(!h)return md(sum[k]);
                   if(h==1)return md(sum[k]*v);
                   if(h==2)return md(sum[k]*v*v*19+m2[k]);
                   return m4[k];
                };
                if(label[i]<0)a[n][i]+=((t&1)?-1:1)*term(j);
                if(label[j]<0)a[n][j]+=term(i);
             }
             for(int i=0;i<18;++i)a[n][i]=md(a[n][i]);
             a[n][18+n]=1;++n;
          }
       }
       vector<int> order;
       for(int i=0;i<18;++i)if(label[i]<0)order.push_back(i);
       stable_sort(order.begin(),order.end(),[&](int i,int j){return abs(sum[i])<abs(sum[j]);});
       for(int j:order){
           int k=rank;while(k<n&&!a[k][j])++k;
           if(k==n){rest[nfree++]=j;continue;}
           swap(a[rank],a[k]);int d=inv[a[rank][j]];
           for(int& v:a[rank])v=md(v*d);
           for(int i=0;i<n;++i)if(i!=rank&&a[i][j]){
               d=a[i][j];for(int p=0;p<36;++p)a[i][p]=md(a[i][p]-d*a[rank][p]);
           }
           piv[rank++]=j;
       }
   }
   int rhs[18]{};
   bool right(const Z& y){
       for(int i=n-1;i>=0;--i){
           int v=0;for(int j=0;j<n;++j)v-=a[i][j+18]*y[j];
           rhs[i]=md(v);if(i>=rank&&rhs[i])return false;
       }
       return true;
   }
};
struct Counts{
   U calls[12]{},ok[12]{},trials[12]{},pass[12]{},test=0,through=0,solved=0,cycles=0;
   void show(int i){
       cout<<"run "<<i<<' '<<test<<' '<<through<<' '<<solved<<' '<<cycles;
       for(auto a:{calls,ok,trials,pass})for(int h=1;h<=11;++h)cout<<' '<<a[h];
       cout<<'\n';
   }
};

struct Assignment {
    int id,idx;
    Z lab,s,c,chosen{},active{},m2{},m4{};
    Poly fixed[18]{},value[18]{};
    int depth[18][12]{};
    Step step[12]{};
    Counts stat;
    vector<int> change,regular;
    bool same=true;

    void init(){
        for(int i=0;i<18;++i){
            same=same&&c[i]==0;
            fixed[i][0]=1;
            for(int k=1;k<=36;++k)fixed[i][k]=md(fixed[i][k-1]*c[i]*inv[k]);
            if(lab[i]<0){
               regular.push_back(i);active[i]=root[37+s[i]];
               assert(nodes[active[i]].count);
            }else{
               change.push_back(i);int h=s[i]>0?1:-1;
               m2[i]=md(h*types[lab[i]].b*inv[2]);
               m4[i]=md(h*types[lab[i]].d*inv[24]);
               assert(types[lab[i]].sum==abs(s[i]));
            }
        }
        for(int e=1;e<=11;++e)step[e].build(e,s,c,m2,m4,lab,same);
    }
    void signs(){
        ++stat.test;
        U a[18];
        for(int i=0;i<18;++i){
           int k=lab[i]<0?nodes[active[i]].row:chosen[i];
           assert(catalog[k].s==s[i]);
           U x=catalog[k].bits;
           a[i]=((x<<c[i])|(x>>(37-c[i]))) & full;
        }
        auto check=[&](int h){
           int r=h%9,d=h%37,n=0;
           for(int i=0;i<18;++i){
              U w=a[shift(i,r)];n+=__builtin_popcountll(a[i]&((w>>d)|(w<<(37-d))));
           }
           return n==165;
        };
        for(int h=9;h<=162;h+=9)if(!check(h))return;
        ++stat.through;
        int miss=0;for(int h=1;h<=332;++h)miss+=!check(h);
        stat.solved+=!miss;
        cout<<"terminal "<<idx<<' '<<miss;
        for(auto v:a)cout<<' '<<v;
        cout<<endl;
    }
    void visit(int e,Step& t,int k){
       if(k<t.nfree){
          int j=t.rest[k];
          for(int z:nodes[active[j]].next){
              depth[j][e]=z;visit(e,t,k+1);
          }
          return;
       }
       ++stat.trials[e];
       for(int p=t.rank-1;p>=0;--p){
          int v=t.rhs[p];
          for(int q=0;q<t.nfree;++q)v-=t.a[p][t.rest[q]]*depth[t.rest[q]][e];
          int j=t.piv[p];v=md(v);
          if(!nodes[active[j]].child[v])return;
          depth[j][e]=v;
       }
       ++stat.pass[e];
       Z saved=active;
       bool end=true;
       for(int i:regular){
          active[i]=nodes[active[i]].child[depth[i][e]];
          assert(active[i]);if(nodes[active[i]].count>1)end=false;
       }
       if(end)signs();
       else {assert(e<11);solve(e+1);}
       active=saved;
    }
    void solve(int e){
        ++stat.calls[e];
        Step& t=step[e];
        int high=t.qv[t.n-1];
        for(int i:regular){
           for(int k=0;k<=high;++k){
              int x=s[i]*fixed[i][k];
              for(int j=1;j<e&&3*j<=k;++j)x+=depth[i][j]*fixed[i][k-3*j];
              value[i][k]=md(x);
           }
        }
        Z y{};
        for(int h=0;h<t.n;++h){
           int r=t.rv[h],q=t.qv[h],v=0;
           for(int i=0;i<18;++i){
              const auto& a=value[i];const auto& b=value[shift(i,r)];
              for(int j=0;j<=q;j+=2)v+=a[j]*b[q-j];
              for(int j=1;j<=q;j+=2)v-=a[j]*b[q-j];
           }
           y[h]=md(v);
        }
        if(!t.right(y))return;
        ++stat.ok[e];
        if(e==1&&same){
           ++stat.cycles;
           cout<<"cycle "<<idx;
           for(int i:change)cout<<' '<<catalog[chosen[i]].bits;
           cout<<'\n';
           return;
        }
        visit(e,t,0);
    }
    void run(int i){
       if(i==int(change.size())){solve(1);return;}
       int j=change[i];
       for(auto& row:types[lab[j]].words){
          int k=chosen[j]=extra.at(s[j]>0?row.mask:row.mask^full);
          const Item& a=catalog[k];
          assert(a.s==s[j]&&a.p[2]==m2[j]&&a.p[4]==m4[j]);
          for(int r=0;r<=35;++r){
             int n=0;for(int q=0;q<=r;++q)n+=a.p[q]*fixed[j][r-q];
             value[j][r]=md(n);
          }
          run(i+1);
       }
    }
};
int main(int argc,char**argv){
    if(argc==3)return centers(argc,argv);
    assert(argc==5);
    load(argv[1]);prepare();
    ifstream f(argv[2]);int p,u,v;vector<Z> rows;
    while(f>>p>>u>>v){
       Z z;for(int& x:z)f>>x;assert(f);rows.push_back(z);
    }
    assert(!rows.empty());
    int n=0,seen=0,lo=atoi(argv[3]),hi=atoi(argv[4]);
    string name;
    while(cin>>name&&name=="hit"){
       Assignment t{};int a,b,d,m;cin>>t.id>>a>>b>>d>>m;
       for(int& i:t.lab)cin>>i;assert(cin);
       t.idx=n++;if(t.idx<lo||t.idx>=hi)continue;
       t.s=rows.at(t.id);
       for(int i=0;i<18;++i)t.c[i]=md(((((i<9?a:b)<<1)>>(i%9))&1)*m*(i<9?1:d));
       t.init();t.run(0);t.stat.show(t.idx);++seen;
    }
    assert(lo>=0&&hi<=n&&seen==hi-lo);
    cout<<"done "<<lo<<' '<<hi<<endl;
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
