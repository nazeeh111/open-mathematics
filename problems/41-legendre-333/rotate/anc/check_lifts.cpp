// Reconstruct the phase test from integer correlations by interpolation.
// Input: nine lists of 42 fiber sums. The variable order is the order
// of the noncentral mixed positions in each list.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <fstream>
#include <map>
#include <vector>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using M=uint32_t;
int mod(int x){x%=3;return x<0?x+3:x;}
int lead(U x){return __builtin_ctzll(x);}
struct Vec {
   U p=0,n=0;
   void assign(int i,int x){assert(!at(i));if(mod(x)==1)p|=1ULL<<i; if(mod(x)==2)n|=1ULL<<i;}
   U mask()const{return p|n;}
   Vec keep(U m)const{return {p&m,n&m};}
   Vec down(int s)const{return {p>>s,n>>s};}
   int at(int i)const{return (int(p>>i)&1)-(int(n>>i)&1);}
   Vec operator-()const{return {n,p};}
   Vec operator+(Vec b)const{
       U a=~mask(),c=~b.mask();
       return {(p&c)|(a&b.p)|(n&b.n),(n&c)|(a&b.n)|(p&b.p)};
   }
   Vec operator-(Vec b)const{return *this+(-b);}
   Vec operator*(int a)const{return a==1?*this:a==-1?-*this:Vec{};}
};
constexpr U first=(1ULL<<18)-1,V=(1ULL<<27)-1;
Vec unit(int i){return {1ULL<<i,0};}
Vec pairup(Vec x,Vec y){return {x.p|(y.p<<27),x.n|(y.n<<27)};}
Vec firsts(Vec x){return x.keep(V);}
constexpr U cols=(1ULL<<54)-1;
struct Model {
   int id,raw[6][37]{},slot[6][37]{},dep[37]{},cut=0;
   int block[27]{},weight[27]{};
   Vec lin[110]{},deriv[54]{},b[54][110]{},offset{};
   Vec qodd[6][27]{},qd[6][27]{},qc[6][3]{};
   void input(int t){
     cin>>id;assert(t==id&&cin);
     int n=0;
     for(int h=0;h<6;++h){
        for(int i=0;i<7;++i){
           int v;cin>>v;assert(cin&&(abs(v)==1||abs(v)==3));
           int a=i<6&&abs(v)==1?n++:-1;
           if(i==6){raw[h][0]=v;slot[h][0]=-1;continue;}
           int r=(1<<i);
           for(int d=0;d<3;++d){
              for(int j:{r,37-r}){
                  assert(!raw[h][j]);
                  raw[h][j]=v;slot[h][j]=a;dep[j]=d;if(a>=0){slot[h][j]+=r==j?0:27;block[a]=h;weight[a]=v;}
              }
              r=r*10%37;
           }
        }
        if(h==2)cut=n;
     }
     assert(n==27);
   }
   void masks(Vec phase,Vec speed,Vec f,U (&pos)[2][9])const{
      for(auto& a:pos)for(auto& v:a)v=0;
      for(int i=0;i<6;++i)for(int j=0;j<37;++j){
         int v=raw[i][j],a=slot[i][j],l=a<0?(j==0&&i>=4?mod(f.at(i-4)):0):mod(phase.at(a)+dep[j]*speed.at(a));
         for(int t=0;t<3;++t)if((v>0)^(abs(v)==1&&l==t))pos[i/3][i%3+3*t]|=1ULL<<j;
      }
   }
   Vec value(Vec phase,Vec speed,Vec f)const{
      U pos[2][9]{};masks(phase,speed,f,pos);
      Vec ans;
      for(int g=0;g<18;++g){
          int d=1<<(g%6);if(g>=12)d=37-d;
          int rel[3]={};
          for(auto& a:pos)for(int j=0;j<9;++j)for(int u=0;u<3;++u){
             U b=a[(j+(g>=6)+3*u)%9];
             U mask=((b>>d)|(b<<(37-d)))&((1ULL<<37)-1);
             rel[u]+=37-2*__builtin_popcountll(a[j]^mask);
          }
          ans.assign(g,rel[1]-rel[2]);
          ans.assign(g+18,rel[1]+rel[2]);
      }
      return ans;
   }
   Vec val(int i,int j=-1)const{
       Vec x{},y{},z{};
       for(int k:{i,j})if(k>=0){
           if(k<54)x=x+unit(k);
           else if(k<108)y=y+unit(k-54);
           else z=z+unit(k-108);
       }
       return value(x,y,z);
   }
   int odd(Vec value,int h)const{return value.at(h+24)-value.at(h+30);}
   void fit(){
       offset=value({},{},{});
       Vec g[110];
       for(int i=0;i<110;++i){
          g[i]=val(i)-offset;lin[i]=g[i].keep(first);
          if(i<54)deriv[i]=val(i,i)-offset-g[i];
       }
       // Reconstruct the polar form by changing physical phases.
       for(int i=0;i<54;++i)for(int j=0;j<110;++j){
          b[i][j]=val(i,j)-offset-g[i]-g[j];
          assert(!(b[i][j].mask()&first));
       }
       for(int h=0;h<6;++h)for(int i=0;i<27;++i){
          qc[h][2].assign(i,odd(deriv[i]-deriv[i+27],h));
          for(int j=0;j<2;++j)qc[h][j].assign(i,odd(b[i][108+j]-b[i+27][108+j],h));
          for(int j=0;j<27;++j){
             qodd[h][j].assign(i,odd(b[i][j]+b[i][27+j]-b[i+27][j]-b[i+27][27+j],h));
             qd[h][j].assign(i,odd(b[i][j+54]+b[i][81+j]-b[i+27][54+j]-b[i+27][81+j],h));
          }
       }
   }
};
struct Short {
    using A=array<int,9>;
    using Key=array<int,5>;
    struct Entry{int f;A x,y;};
    map<Key,vector<A>> left;
    vector<Entry> pairs;
    vector<int> codes[729];
    int totals[6]={-9,-1,11,-11,1,11};
    int central(int k,int t,int f)const{
        if(!k)return 1;
        int majority=k==1||k==2||k==5?-1:1;
        int j=k<4?0:k==4?f/3:f%3;
        return t==j?-majority:majority;
    }
    int index(const Entry& e)const{
         int n=0;
         for(int k=5;k>=0;--k){
            auto& a=k<3?e.x:e.y;
            n=3*n+mod(a[k%3+6]-central(k,2,e.f));
         }
         return n;
    }
    void extend(int k,int i,int f,A x,int leftcost){
       if(i==3){
           Key key{};
           for(int s=0;s<5;++s){
              for(int j=0;j<9;++j)key[s]+=x[j]*x[(j+9-s)%9];
              if(k)key[s]=(s?-74:594)-key[s];
           }
           if(!k){left[key].push_back(x);return;}
           auto it=left.find(key);
           if(it!=left.end())for(auto& u:it->second){
              Entry e{f,u,x};codes[index(e)].push_back(int(pairs.size()));pairs.push_back(e);
           }
           return;
       }
       for(int z=23;z>=-23;z-=2)for(int y=23;y>=-23;y-=2){
          int a=totals[3*k+i]-z-y,cost=a*a+y*y+z*z;
          if(cost>leftcost)continue;
          int rep=i+3*k,b=mod(a-central(rep,0,f));
          if(mod(y-central(rep,1,f))!=b||mod(z-central(rep,2,f))!=b)continue;
          x[i]=a;x[i+3]=y;x[i+6]=z;
          extend(k,i+1,f,x,leftcost-cost);
       }
    }
    Short(){
       extend(0,0,0,{},585);
       for(int i=0;i<9;++i)extend(1,0,i,{},585);
       assert(pairs.size()==18974);
    }
} all;
struct Solve {
    U axes=0;
    Vec col[55],op[55];
    bool reduce(Vec g,Vec& h,bool keep=false){
       while(g.mask()){
          int i=lead(g.mask());
          if(!((axes>>i)&1)){
             if(keep){
                axes|=1ULL<<i;
                col[i]=g*g.at(i);op[i]=h*g.at(i);
             }
             return false;
          }
          if(g.at(i)>0){h=h-op[i];g=g-col[i];}
          else{h=h+op[i];g=g+col[i];}
       }
       return true;
    }
};
int count(U w){return __builtin_popcountll(w);}
int inner(Vec x,Vec y){return mod(count((x.p&y.p)|(x.n&y.n))-count((x.n&y.p)|(x.p&y.n)));}
struct Row{
   U plus=0,minus=0;int need[3]{},k=0;
   int value(U w)const{return count(w&plus)-count(w&minus);}
   int size()const{return count(plus|minus);}
};
struct Stats{
   U slope=0,hit=0,systems=0,ok=0,ex=0,choices=0,signs=0,plain=0,through=0,exact=0;
   U rank[55]{},rx[28]{},ry[28]{},rz[28]{};
   void show(){
       cout<<"results";
       for(U x:{slope,hit,systems,ok,ex,choices,signs,plain,through,exact})cout<<' '<<x;
       for(U x:rank)cout<<' '<<x;
       for(auto a:{rx,ry,rz})for(int i=0;i<28;++i)cout<<' '<<a[i];
       cout<<endl;
   }
};
struct Run{
   Model& m; Stats& s;
   int base[6]{},n=0,na=0,nb=0,nc=0,key=0;
   bool sample=true;
   U add[54][3][3]{},uniform[6]{};
   Vec speed,center,free[54],ev[27],od[27],rest[27],odd0[6];
   Vec rhs[3]{};
   Solve root;
   bool even,tested=false;
   Row row[6]{};
   explicit Run(Model& x, Stats& y):m(x),s(y){}
   void prepare(Vec w){
       speed=w;
       assert(speed.mask());++s.slope;
       even=!(firsts(w)-w.down(27)).mask();
       for(int t=0;t<6;++t){
          row[t].k=t;
          for(int j=1;j<=32;j*=2)if(abs(m.raw[t][j])==3)base[t]+=2*m.raw[t][j];
       }
       Vec eq[54],check{};
       rhs[0]=m.offset.keep(first);
       for(int i=0;i<54;++i){
           int j=i%27,a=m.block[j],v=m.weight[j];eq[i]=m.lin[i];
           if(w.at(i))base[a]+=v;
           else{
              base[a]+=3*v;
              (v>0?row[a].plus:row[a].minus)|=1ULL<<i;
              eq[i].assign(a+36,v);
           }
       }
       for(int i=5;i>=0;--i)key=3*key+mod(base[i]);
       sort(row,row+6,[](auto& x,auto& y){return x.size()<y.size();});
       int gauge=54;
       for(int j=0;j<27;++j){
          if(w.at(j)){gauge=j;break;}
          if(w.at(27+j)){gauge=27+j;break;}
       }
       assert(gauge<54);
       eq[gauge].assign(42,1);if(even)eq[gauge+27].assign(42,1);
       rhs[1]=m.lin[108];rhs[2]=m.lin[109];
       for(U bits=w.mask();bits;bits&=bits-1){
          int i=lead(bits),v=w.at(i);
          check=check+m.lin[i]*v;
          rhs[0]=rhs[0]+(m.lin[i+54]+m.deriv[i].keep(~first))*v;
          for(U z=w.mask();z;z&=z-1){
             int j=lead(z);
             check=check+m.b[i][j]*(v*w.at(j));
             rhs[0]=rhs[0]+m.b[i][j+54]*(v*w.at(j));
          }
          for(int j=0;j<54;++j)eq[j]=eq[j]+m.b[i][j]*v;
          for(int j=1;j<3;++j)rhs[j]=rhs[j]+m.b[i][107+j]*v;
       }
       assert(!check.mask());
       for(int i=0;i<54;++i){
           Vec z=unit(i);
           if(root.reduce(eq[i],z,true))free[n++]=z;
       }
       if(!even){
           for(int t=0;t<6;++t)for(int j=1;j<37;++j){
              int k=m.slot[t][j],d=m.raw[t][j];
              if(k<0){if(d>0)uniform[t]|=1ULL<<j;continue;}
              for(int u=0;u<3;++u){
                 int phase=mod(u+m.dep[j]*w.at(k));
                 for(int h=0;h<3;++h)if((h==phase)^(d>0))add[k][u][h]|=1ULL<<j;
              }
           }
           return;
       }
       Solve split;
       for(int j=0;j<n;++j){
           Vec a=free[j],half=-firsts(a)-a.down(27);
           if(split.reduce(half,a,true)){
               assert(!(firsts(a)+a.down(27)).mask());od[nb++]=firsts(a);
           }else ev[na++]=half;
       }
       for(int h=0;h<6;++h){
           odd0[h]=m.qc[h][2];
           for(U z=firsts(w).mask();z;z&=z-1){
              int j=lead(z);
              odd0[h]=odd0[h]+m.qd[h][j]*w.at(j);
           }
       }
   }
   const Short::Entry *e=nullptr;
   void validate(Vec v){
       Vec q=m.value(v,speed,center),a=m.value(v+speed,speed,center),b=m.value(v-speed,speed,center);
       assert(!(q.mask() & first)&&!(q-a).mask()&&!(q-b).mask());
       for(auto& r:row){
           assert(!mod(r.value(v.p)-r.value(v.n)-r.need[1]+r.need[2]));
       }
   }
   void actual(Vec v){
       if(even||sample)validate(v);
       if(even){
           Vec q=m.value(v,speed,center);
           for(int i=0;i<6;++i)assert(!mod(m.odd(q,i)));
       }
       ++s.signs;if(!(firsts(v)-v.down(27)).mask())++s.plain;
       U pos[2][9];
       if(even)m.masks(v,speed,center,pos);
       else{
          for(int t=0;t<6;++t)for(int h=0;h<3;++h)
             pos[t/3][t%3+3*h]=uniform[t]|U(all.central(t,h,e->f)>0);
          for(int i=0;i<54;++i){
             int t=m.block[i%27];
             U *a=pos[t/3]+t%3,*x=add[i][mod(v.at(i))];
             a[0]|=x[0];a[3]|=x[1];a[6]|=x[2];
          }
          if(sample){
             U test[2][9];m.masks(v,speed,center,test);
             for(int b=0;b<2;++b)for(int i=0;i<9;++i)assert(test[b][i]==pos[b][i]);
             sample=false;
          }
       }
       for(int i=0;i<9;++i){
          assert(2*count(pos[0][i])-37==e->x[i]);
          assert(2*count(pos[1][i])-37==e->y[i]);
       }
       auto fail=[&](int r){
          int c=0,d=r%37;
          for(auto& a:pos)for(int i=0;i<9;++i){
             U q=a[(i+r)%9];
             c+=count(a[i]&((q>>d)|(q<<(37-d))));
          }
          return c!=167;
       };
       for(int h=9;h<333;h+=9)if(fail(h))return;
       ++s.through;int bad=0;
       for(int h=1;h<333;++h)bad+=fail(h);
       cout<<"reached "<<bad;
       for(auto& a:pos)for(U g:a)cout<<' '<<(((1ULL<<37)-1)^g);
       cout<<endl;
       s.exact+=!bad;
   }
   void finish(Vec v){
       ++s.choices;
       for(auto& r:row){
          if(r.value(v.p)!=r.need[1]||r.value(v.n)!=r.need[2])return;
       }
       actual(v);
   }
   void generate(const Vec* arr,int r,Vec v){
       if(r==0){finish(v);return;}
       Vec b=arr[--r];
       generate(arr,r,v);generate(arr,r,v-b);generate(arr,r,v+b);
   }
   Vec partial[6]{};
   void useEven(int k,Vec x){
      if(k>0){
          --k;useEven(k,x);useEven(k,x-ev[k]);useEven(k,x+ev[k]);return;
      }
      ++s.ex;
      Vec diff[6];
      for(int h=0;h<6;++h){
          diff[h]=partial[h];
          for(U z=x.mask();z;z&=z-1){
             int j=lead(z);diff[h]=diff[h]+m.qodd[h][j]*x.at(j);
          }
      }
      Solve p;nc=0;
      for(int j=0;j<nb;++j){
         Vec col{},a=od[j];
         for(int h=0;h<6;++h)col.assign(h,inner(diff[h],a));
         if(p.reduce(col,a,true))rest[nc++]=pairup(a,-a);
      }
      ++s.rz[nc];
      generate(rest,nc,pairup(x,x));
   }
   bool attempt(int i){
       e=&all.pairs[i];
       center={};center.assign(0,e->f/3);center.assign(1,e->f%3);
       Vec h=rhs[0]+rhs[1]*center.at(0)+rhs[2]*center.at(1);
       for(auto& r:row){
           int t=r.k,rem=count(r.plus);
           auto& a=t<3?e->x:e->y;
           for(int j=0;j<3;++j){
              int u=base[t]+all.central(t,j,e->f)-a[t%3+3*j];
              assert(u%6==0);r.need[j]=u/6;
              rem-=max(0,r.need[j]);
           }
           assert(r.need[0]+r.need[1]+r.need[2]==r.value(cols));
           if(rem<0)return false;
           h.assign(t+36,r.need[2]-r.need[1]);
       }
       ++s.systems;
       Vec x{};
       // Each stored pivot image is carried by a physical column, so
       // reducing the constant leaves the *negative* preimage.
       if(!root.reduce(h,x))return true;
       if(!tested){
          validate(x);
          for(int j=0;j<n;++j)validate(x+free[j]);
          tested=true;
       }
       ++s.ok;++s.rank[n];assert(n<=24);
       if(!even)generate(free,n,x);
       else {
           ++s.rx[na];++s.ry[nb];
           for(int h=0;h<6;++h)partial[h]=odd0[h]+m.qc[h][0]*center.at(0)+m.qc[h][1]*center.at(1);
           useEven(na,-firsts(x)-x.down(27));
       }
       return true;
   }
   void run(Vec w){
       if(!w.mask())return;
       prepare(w);
       int valid=0;
       for(auto i:all.codes[key])valid+=attempt(i);
       s.hit+=valid!=0;
   }
};
int main(int argc,char**argv){
   assert(argc==6);
   int k=atoi(argv[1]),mode=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);
   if(k<0){
       for(auto& p:all.pairs){
           cout<<p.f;for(auto& a:{p.x,p.y})for(int i:a)cout<<' '<<i;
           cout<<'\n';
       }
       return 0;
   }
   Model m;
   for(int i=0;i<9;++i){Model x{};x.input(i);if(i==k)m=x;}
   assert(k==m.id);m.fit();
   vector<Vec> todo;
   ifstream f(argv[5]);
   if(mode==0){
      U z;
      while(f>>z){
          Vec x{};
          for(int i=26;i>=0;--i){x.assign(i,z%3);z/=3;}
          assert(!z);todo.push_back(pairup(x,x));
      }
   }else{
      int flag;U a,b,c,d;
      while(f>>flag>>a>>b>>c>>d)if(flag==mode-1){
          Vec x{a,b},y{c,d};
          assert(count(x.mask()&y.mask())==flag && flag>=0 && flag<2);
          Vec v=pairup(x+y,y-x);
          todo.push_back(v);todo.push_back(-v);
      }
   }
   assert(lo>=0&&lo<int(todo.size()));
   if(hi<0)hi=int(todo.size());
   assert(lo<hi&&hi<=int(todo.size()));
   Stats stat;
   for(int i=lo;i<hi;++i)Run(m,stat).run(todo[i]);
   stat.show();cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
