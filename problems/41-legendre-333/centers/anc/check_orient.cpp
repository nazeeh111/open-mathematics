// Second enumeration of zero sums of exceptional types.
// Store the smaller sorted half. Do not reduce the initial subsums by symmetry.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using R=array<int,9>;
using T=array<int,18>;
using V=vector<int>;
using Q=array<int,4>;
int field(int a){int t=a%37;return t<0?t+37:t;}
constexpr U all=(U(1)<<37)-1;
int iv[37];
int small(int t){return min(t%37,37-t%37)-1;}
int n;
struct Word {U w;int a,b;};
struct Node{
   int weight,y,z;
   T defect;
   vector<Word> group;
   int mapto[18];
   U key;
};
Node node[72];
void rows(const char* path){
    for(int a=1;a<=36;++a)for(int b=1;b<=36;++b)if(a*b%37==1)iv[a]=b;
    map<T,int> idx;
    ifstream f(path);
    string tag;
    int count=0;
    while(f>>tag){
       if(tag!="partial"){string v;getline(f,v);continue;}
       U w;f>>w;assert(f);
       string v;getline(f,v);
       auto test=[w](int r){return __builtin_popcountll(w&((w>>r)|(w<<(37-r))));};
       T d{};
       for(int k=1;k<=18;++k){
           int a=test(10*k%37)-test(k);
           assert(abs(a)<=4&&a%4==0);
           d[k-1]=a/4;
       }
       R p{};
       for(U q=w;q;q&=q-1){
          int j=__builtin_ctzll(q),y=-2;
          for(int& x:p){x+=y;y=field(y*j);}
       }
       int h=p[0]+37;
       assert((h==1||h==9)&&p[1]%37==0&&d!=T{});
       int y=field(p[2]*iv[2]),z=field(p[4]*iv[24]);
       auto r=idx.find(d);
       if(r==idx.end()){
           assert(n<72);
           node[n].defect=d;node[n].weight=h;
           node[n].y=y;node[n].z=z;
           idx.emplace(d,n++);
       }
       auto& a=node[idx.at(d)];
       assert(a.weight==h&&a.y==y&&a.z==z);
       a.group.push_back({w,field(p[3]*iv[6]),field(p[5]*iv[120%37])});
       ++count;
    }
    assert(count==180&&n==72);
    for(int j=0;j<n;++j){
       auto& u=node[j];
       for(int z:u.defect)u.key=u.key*9+z;
       set<int> orbit;
       for(int i=0,h=1;i<18;++i,h=h*2%37){
          T v{};
          for(int s=0;s<18;++s)v[s]=u.defect[small((s+1)*h)];
          u.mapto[i]=idx.at(v);orbit.insert(idx.at(v));
       }
       assert(orbit.size()==18);
       assert(u.group.size()==2||u.group.size()==4);
    }
}
// Direct null space of the first moment, quadratic evaluation on its lines.
struct Basis{
    R sum{};
    R f[8]{};
    int n=0;
    void init(R a){
       sum=a;
       R mat[4]{};
       for(int i=0;i<9;++i)for(int t=1;t<=4;++t)
          mat[t-1][i]=field(a[i]*(a[(i+9-t)%9]-a[(i+t)%9]));
       int pivot[4]{},rank=0;
       bool used[9]{};
       for(int j=8;j>=1;--j){
          int p=rank;
          while(p<4&&!mat[p][j])++p;
          if(p==4)continue;
          swap(mat[p],mat[rank]);
          int v=iv[mat[rank][j]];
          for(int& z:mat[rank])z=field(z*v);
          for(int t=0;t<4;++t)if(t!=rank){
             int h=mat[t][j];
             for(int i=1;i<9;++i)mat[t][i]=field(mat[t][i]-h*mat[rank][i]);
          }
          used[j]=true;
          pivot[rank++]=j;
       }
       for(int j=1;j<9;++j)if(!used[j]){
          f[n][j]=1;
          for(int i=0;i<rank;++i)f[n][pivot[i]]=field(-mat[i][j]);
          ++n;
       }
       assert(n==4||n==5);
    }
};
struct Ray{int row;int head,value;};
struct Quadratics{
    Basis w;
    vector<Ray> rays;
    int slots[52061];
    Q form[5][5]{};
    R p{};
    static int loc(Q v,int& val){
       int i=3;
       while(i>=0&&!v[i])--i;
       if(i<0){val=0;return 52060;}
       int u=iv[v[i]];
       val=v[i];
       int s=0;
       while(i-->0)s=s*37+v[i]*u%37+1;
       return s;
    }
    void insert(Q q){
       for(int& k:q)k=field(k);
       int a=0;
       int id=loc(q,a);
       assert(0<=id&&id<52060+1);
       int k=0;for(int i=w.n-1;i>=0;--i)k=k*37+p[i];
       rays.push_back({k,slots[id],a});
       slots[id]=int(rays.size())-1;
    }
    void next(int t,Q q){
        if(t==w.n){insert(q);return;}
        Q step{};
        for(int i=0;i<t;++i)for(int u=0;u<4;++u)step[u]+=form[t][i][u]*p[i];
        for(int v=0;v<37;++v){
            p[t]=v;
            Q b;
            for(int u=0;u<4;++u)b[u]=q[u]+v*(step[u]+v*form[t][t][u]);
            next(t+1,b);
        }
        p[t]=0;
    }
    void init(R a){
       w.init(a);
       fill(slots,slots+52061,-1);
       for(int i=0;i<w.n;++i)for(int j=0;j<=i;++j)for(int r=1;r<=4;++r){
          int y=0;
          for(int t=0;t<9;++t){
             int h=(t+r)%9;
             y+=a[t]*a[h]*(w.f[i][h]-w.f[i][t])*(w.f[j][h]-w.f[j][t]);
          }
          form[i][j][r-1]=field(y*(i==j?1:2));
       }
       rays.reserve(w.n==4?52060:1926221);
       for(int i=0;i<w.n;++i){
          p[i]=1;next(i+1,form[i][i]);p[i]=0;
       }
       assert(rays.size()==size_t(w.n==4?52060:1926221));
    }
    R center(int i,int z)const{
       R x{};
       int k=rays[i].row;
       for(int j=0;j<w.n;++j,k/=37)for(int t=0;t<9;++t)x[t]+=z*(k%37)*w.f[j][t];
       for(int& c:x)c=field(c);
       return x;
    }
};// Expand signed row sums as exponential generating series through degree five.
// Only the unrestricted third moments are eliminated. Divide the actual
// exceptional orientations into two halves in the remaining equations.
struct Counter{
    U places=0,signs=0,centers=0,zero=0,matched=0,emitted=0;
    void report(int ordinal)const{
       cout<<"total "<<ordinal<<' '<<places<<' '<<signs<<' '<<centers<<' '<<zero<<' '<<matched<<' '<<emitted<<endl;
    }
};
struct Entry{int u,v,code;};
struct Table{
    int prev[512],head[1369]{};
    unsigned used[1369]{},step=0;
    Entry rows[512];
    int size=0;
    void clear(){++step;assert(step);size=0;}
    void add(int u,int v,int c){
       int h=u*37+v;
       if(used[h]!=step){used[h]=step;head[h]=-1;}
       assert(size<512);rows[size]={u,v,c};prev[size]=head[h];head[h]=size++;
    }
    int find(int u,int v)const{
       int h=u*37+v;
       return used[h]==step?head[h]:-1;
    }
} table;
struct Mate{
    using Matrix=array<array<int,19>,8>;
    Matrix a{};
    int n=0,f=0,rank=0,h1=0,h2=0;
    int id;
    R perm{},pivot{},freepos{},s,x,c,dig{};
    array<U,9> out{};
    R ua{},ub{};
    int pairval[9][4][2];
    Counter* stats;
    void init(R sum,R centers,R label,R b,R d,int index,Counter& t){
       ++t.centers;if(centers==R{})++t.zero;
       s=sum;c=centers;x=label;stats=&t;id=index;
       for(int r=1;r<=4;++r){
          auto& u=a[2*r-2];auto& v=a[2*r-1];
          for(int i=0;i<9;++i){
             int j=(i+r)%9;
             int z=field(c[j]-c[i]),e[6]={1};
             for(int k=1;k<=5;++k)e[k]=field(e[k-1]*z*iv[k]);
             int g=s[i]*s[j],h=s[i]*b[j]+b[i]*s[j],l=s[i]*d[j]+s[j]*d[i]+b[i]*b[j];
             u[18]+=g*e[4]+h*e[2]+l;
             v[18]+=g*e[5]+h*e[3]+l*e[1];
             u[i]-=s[j]*z;u[j]+=s[i]*z;
             v[i]-=s[j]*e[2]+b[j];v[j]+=s[i]*e[2]+b[i];
             v[i+9]-=s[j];v[j+9]+=s[i];
          }
          for(int& z:u)z=field(z);
          for(int& z:v)z=field(z);
       }
       for(int i=8;i>=0;--i)if(x[i]<0){
           int j=rank;
           while(j<8&&!a[j][i])++j;
           if(j==8){freepos[f++]=i;continue;}
           swap(a[rank],a[j]);
           int v=iv[a[rank][i]];
           for(int& z:a[rank])z=field(v*z);
           for(int k=0;k<8;++k)if(k!=rank&&a[k][i]){
              int u=a[k][i];
              for(int t=0;t<19;++t)a[k][t]=field(a[k][t]-u*a[rank][t]);
           }
           pivot[rank++]=i;
       }
       assert(rank<=6);
       h1=rank;h2=rank+1;
       int z=0;
       for(int i=0;i<9;++i)if(x[i]>=0){
          auto& g=node[x[i]].group;
          perm[n++]=i;z+=g.size()==4?2:1;
          int r=s[i]<0?-1:1;
          for(int t=0;t<int(g.size());++t)for(int p:{0,1}){
              auto& row=a[p?h2:h1];
              pairval[i][t][p]=field(r*(g[t].a*row[i]+g[t].b*row[i+9]));
          }
       }
       int m=0,digits=0;
       for(;m<n;++m){
          int e=node[x[perm[m]]].group.size()==4?2:1;
          if(2*(digits+e)>z)break;
          digits+=e;
       }
       table.clear();
       split<true>(0,m,0,0,0);
       split<false>(m,n,a[h1][18],a[h2][18],0);
    }
    template<bool store>void split(int j,int h,int a0,int b0,int code){
       if(j==h){
          if(store)table.add(field(a0),field(b0),code);
          else{
             for(int t=table.find(field(-a0),field(-b0));t>=0;t=table.prev[t])finish(code+table.rows[t].code);
          }
          return;
       }
       int i=perm[j];
       int size=int(node[x[i]].group.size());
       for(int v=0;v<size;++v)split<store>(j+1,h,a0+pairval[i][v][0],b0+pairval[i][v][1],code+(v<<(2*j)));
    }
    void finish(int k){
       for(int t=0;t<n;++t){
          int i=perm[t];auto& w=node[x[i]].group[(k>>(2*t))&3];
          ua[i]=s[i]<0?-w.a:w.a;
          ub[i]=s[i]<0?-w.b:w.b;
          out[i]=37+(s[i]<0?(all^w.w):w.w);
       }
       for(int h=rank;h<8;++h){
          int y=a[h][18];for(int j=0;j<n;++j){int i=perm[j];y+=a[h][i]*ua[i]+a[h][i+9]*ub[i];}
          if(field(y))return;
       }
       ++stats->matched;
       for(int h=0;h<rank;++h){
          int y=a[h][18];for(int j=0;j<n;++j){int i=perm[j];y+=a[h][i]*ua[i]+a[h][i+9]*ub[i];}
          dig[h]=field(-y);
       }
       emit(0);
    }
    void emit(int k){
       if(k<f){
          int i=freepos[k];
          for(int j=0;j<37;++j){ua[i]=j;out[i]=j*6%37;emit(k+1);}
          return;
       }
       ++stats->emitted;
       for(int i=0;i<rank;++i){
           int y=dig[i];for(int j=0;j<f;++j)y-=a[i][freepos[j]]*ua[freepos[j]];
           out[pivot[i]]=field(6*y);
       }
       cout<<"item "<<id;
       for(int v:c)cout<<' '<<v;
       for(U v:out)cout<<' '<<v;
       cout<<'\n';
    }
};struct Family{
    V label,turn;int a,b;
    void build(const V& u,int h){
       label=u;
       b=0;for(int i:label)b+=node[i].weight==9;
       a=int(u.size())-b;
       for(int t=0;t<18;++t){
          V v;for(int i:u)v.push_back(node[i].mapto[t]);
          sort(v.begin(),v.end());assert(u<=v);
          if(u==v)turn.push_back(t);
       }
       assert(int(turn.size())==h);
    }
};
struct Trial{
    Quadratics q;
    R s{},x{},b{},d{},remaining{};
    int id=0,na=0,nb=0;
    R order{};
    Counter stats;
    void start(R w,int t){
       s=w;id=t;
       q.init(s);
       for(int e:{1,9})for(int i=0;i<9;++i)if(abs(s[i])==e){
          order[na+nb]=i;
          if(e==1)++na;else ++nb;
       }
       x.fill(-1);
    }
    void test(){
       int total=1;
       Q y{};
       for(int i=0;i<9;++i){
          b[i]=d[i]=0;
          if(x[i]<0)continue;
          auto& t=node[x[i]];
          assert(abs(s[i])==t.weight);
          int z=s[i]<0?-1:1;
          b[i]=field(t.y*z);d[i]=field(t.z*z);total*=int(t.group.size());
       }
       ++stats.places;stats.signs+=total;
       for(int t=1;t<=4;++t){
          int z=0;
          for(int i=0;i<9;++i){int j=(i+t)%9;z+=s[i]*b[j]+s[j]*b[i];}
          y[t-1]=field(-2*z);
       }
       int v;
       int key=q.loc(y,v);
       if(!v)Mate{}.init(s,{},x,b,d,id,stats);
       for(int h=q.slots[key];h>=0;h=q.rays[h].head)for(int z=1;z<=18;++z){
          if((q.rays[h].value*z*z-v)%37)continue;
          Mate{}.init(s,q.center(h,z),x,b,d,id,stats);
       }
    }
    void assign(const Family& u,int t,int j,int used){
        if(t==na+nb){
            assert(j==int(u.label.size()));
            test();return;
        }
        if(na+nb-t+j>int(u.label.size())&&t<na)assign(u,t+1,j,used);
        if(t<na&&j==u.a)return;
        int pos=order[t],last=-1;
        for(int p=0;p<int(u.label.size());++p){
            if((used>>p)&1)continue;
            int i=u.label[p];
            if(i==last||node[i].weight!=abs(s[pos]))continue;
            last=i;
            if(j==0){
               bool skip=false;for(int h:u.turn)skip|=node[i].mapto[h]<i;
               if(skip)continue;
            }
            x[pos]=i;
            assign(u,t+1,j+1,used|(1<<p));x[pos]=-1;
        }
    }
};
int main(int argc,char**argv){
    assert(argc==9);
    rows(argv[7]);int k=atoi(argv[1]),b=atoi(argv[2]);
    int lo=atoi(argv[3]),hi=atoi(argv[4]),left=atoi(argv[5]),right=atoi(argv[6]);
    vector<Family> families;
    {
       ifstream f(argv[8]);string tag;
       while(f>>tag){
          if(tag!="shape"){string z;getline(f,z);continue;}
          int r,h,t;
          f>>r>>t>>h;V v(r);for(int& y:v)f>>y;assert(f);
          if(r==k&&t==b){
             Family a{};a.build(v,h);assert(a.b==b);
             families.push_back(a);
          }
       }
    }
    assert(0<=left&&left<right&&right<=int(families.size()));
    int count=0;
    R s{};string tag;
    while(cin>>tag){
        int f;cin>>f;
        for(int& t:s)cin>>t;
        assert(tag=="word"&&cin);
        int a=0,v=0;
        for(int t:s){a+=abs(t)==1;v+=abs(t)==9;}
        if(v!=b||a<k-b)continue;
        int id=count++;if(id<lo||id>=hi)continue;
        Trial z{};z.start(s,id);
        for(int j=left;j<right;++j)z.assign(families[j],0,0,0);
        z.stats.report(id);
    }
    assert(0<=lo&&lo<hi&&hi<=count);
    cout<<"done "<<k<<' '<<b<<' '<<lo<<' '<<hi<<' '<<left<<' '<<right<<' '<<count<<' '<<families.size()<<endl;
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
