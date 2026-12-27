// Match ordered placements directly and enumerate both absolute distances.
#include <algorithm>
#include <array>
#include <cassert>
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
int pres[37],iv[37];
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

struct Lists{
   int k,b;
   V seq;
   map<T,vector<V>> by;
   vector<V> all;
   void halves(bool fill,int i,int e,T sum){
       if(i==e){
          if(fill)by[sum].push_back(seq);
          else{
             auto it=by.find(sum);if(it==by.end())return;
             for(auto& v:it->second){
                V p=v;
                for(int j=k/2;j<k;++j)p[j]=seq[j];
                all.push_back(p);
             }
          }
          return;
       }
       for(int j=0;j<72;++j)if(node[j].weight==(i>=k-b?9:1)){
           if(!i&&*min_element(node[j].mapto,node[j].mapto+18)!=j)continue;
           T t=sum;
           for(int a=0;a<18;++a)t[a]+=(fill?1:-1)*node[j].defect[a];
           seq[i]=j;halves(fill,i+1,e,t);
       }
   }
   void run(){
       seq.assign(k,-1);
       halves(true,0,k/2,{});halves(false,k/2,k,{});
       if(k==1||k==2)assert(all.empty());
       cerr<<"sets "<<k<<' '<<b<<' '<<all.size()<<endl;by.clear();
   }
   U places=0,hits=0,zero=0;
};
struct Half{int code,step,next;Q q;};
struct Hit{int i,j,s,t,next;};
constexpr int width=37*37*37*37;
int header[width],second[width];
int tag(Q q){return field(q[0])+37*(field(q[1])+37*(field(q[2])+37*field(q[3])));}
struct Check{
   T s;int id;
   V one,nine;
   Q contribution[18][72];
   vector<Half> left;
   vector<Hit> slot;
   vector<int> resetL,resetF;
   void init(){
       for(int i=0;i<18;++i){
          for(int j=0;j<72;++j){
              for(int h=1;h<=4;++h){
                 int a=s[9*(i/9)+(i+h)%9],b=s[9*(i/9)+(i+9-h)%9];
                 contribution[i][j][h-1]=field((s[i]>0?2:-2)*node[j].y*(a+b));
              }
          }
          if(abs(s[i])==1)one.push_back(i);
          if(abs(s[i])==9)nine.push_back(i);
       }
       for(int side=0;side<2;++side)for(int m=0;m<256;++m){
          Q l{},q{};
          for(int i=1;i<9;++i)if((m>>(i-1))&1){
             int r=i+9*side;
             for(int h=1;h<=4;++h){
               int a=s[9*side+(i+h)%9],b=s[9*side+(i+9-h)%9];
               l[h-1]+=s[r]*(b-a);
               q[h-1]+=s[r]*(b+a-2*a*((m<<1)>>((i+h)%9)&1));
             }
          }
          for(int x=1;x<=(m?36:1);++x){
             Q l1{},q1{};
             for(int u=0;u<4;++u){
                 l1[u]=field(l[u])*x*(side?-1:1);q1[u]=field(q[u])*x*x;
             }
             int z=tag(l1);
             if(!side){
                left.push_back({m,x,header[z],q1});header[z]=int(left.size())-1;
                resetL.push_back(z);continue;
             }
             for(int i=header[z];i>=0;i=left[i].next){
                auto u=left[i];
                if((u.code?u.step:x)>18)continue;
                Q r{};for(int j=0;j<4;++j)r[j]=-u.q[j]-q1[j];
                int v=tag(r);
                slot.push_back({u.code,m,u.step,x,second[v]});
                second[v]=int(slot.size())-1;resetF.push_back(v);
             }
          }
       }
   }
   void emit(Lists& h,const V& pos,const V& seq,int p){
      // Convert the first-label normalization to the other convention
      // only on output, without quotienting by the stabilizer of the sums.
      ++h.hits;
      auto& y=slot[p];
      int a=y.i?y.s:y.j?y.t:0;
      int d=y.i&&y.j?y.t*iv[y.s]%37:y.i||y.j?1:0;
      if(!a)++h.zero;
      int best=0,g=0;V order;
      for(int i=0,b=1;i<18;++i,b=2*b%37){
         V op;for(int x:seq)op.push_back(node[x].mapto[i]);
         int u=op[0];sort(op.begin(),op.end());op.push_back(u);
         if(!i||op<order){order=op;best=i;g=b;}
      }
      T v;v.fill(-1);for(int j=0;j<h.k;++j)v[pos[j]]=node[seq[j]].mapto[best];
      int c=a*iv[g]%37;
      cout<<"hit "<<id<<' '<<y.i<<' '<<y.j<<' '<<d<<' '<<min(c,37-c);
      for(int x:v)cout<<' '<<x;
      cout<<"\n";
   }
   void test(Lists& h){
      if(h.b!=int(nine.size())||int(one.size())<h.k-h.b)return;
      for(int v=0;v<(1<<one.size());++v)if(__builtin_popcount(v)==h.k-h.b){
         V pos;
         for(unsigned i=0;i<one.size();++i)if(v>>i&1)pos.push_back(one[i]);
         pos.insert(pos.end(),nine.begin(),nine.end());
         h.places+=h.all.size();
         for(const V& col:h.all){
            Q y{};
            for(int i=0;i<h.k;++i)for(int j=0;j<4;++j)y[j]+=contribution[pos[i]][col[i]][j];
            for(int j=second[tag(y)];j>=0;j=slot[j].next)emit(h,pos,col,j);
         }
      }
   }
   void clear(){
       for(int i:resetL)header[i]=-1;
       for(int i:resetF)second[i]=-1;
   }
};
int centers(int argc,char**argv){
   assert(argc==2);
   rows(argv[1]);vector<Lists> all;
   for(int k=1;k<=6;++k)for(int b=0;b<=k;b+=3){
       Lists v{};v.k=k;v.b=b;
       if(k==1)continue;
       v.run();if(!v.all.empty())all.push_back(std::move(v));
   }
   fill(header,header+width,-1);fill(second,second+width,-1);
   int i=0,p,u,b;
   while(cin>>p>>u>>b){
      Check q{};q.id=i++;
      for(int& k:q.s)cin>>k;assert(cin);
      q.init();for(auto& h:all)q.test(h);q.clear();
   }
   assert(i==2407);
   for(auto& h:all)cout<<"total "<<h.k<<' '<<h.b<<' '<<h.places<<' '<<h.hits<<' '<<h.zero<<'\n';
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
   return 0;
}
#include <numeric>
// Use a local variable t=X-1, with X^37=1. The invariant
// J=sum_{h=1,10,26}(X^h-X^(-h)) starts with t^3.
using Poly=array<int,36>;
Poly pas[37],J[12];
Poly times(const Poly& x,const Poly& y){
    Poly z{};
    for(int i=0;i<36;++i)for(int j=0;j<=i;++j)z[i]+=x[j]*y[i-j];
    for(int& i:z)i=field(i);
    return z;
}
struct Fac{
    Poly plus{},minus{};
    Fac(){}
    Fac(U w,int c){
       for(int i=0;i<37;++i){
          int v=w>>i&1?-1:1;
          for(int j=0;j<36;++j){
              plus[j]+=v*pas[field(i+c)][j];minus[j]+=v*pas[field(-i-c)][j];
          }
       }
       for(auto p:{&plus,&minus})for(int& v:*p)v=field(v);
    }
    void adjust(const Fac& a,int w,int lo){
       for(int i=lo;i<36;++i){
          plus[i]=field(plus[i]+w*a.plus[i]);
          minus[i]=field(minus[i]+w*a.minus[i]);
       }
    }
};
using Labels=array<int,12>;
struct Block{
    U w;
    Labels k;
};
map<int,vector<Block>> book;
struct Bin{
   vector<int> choices;
   int next[37]{};
   U bits=0;int total=0;
};
vector<Bin> trie(1);
map<int,int> top;
void prepare(){
   pas[0][0]=1;
   for(int i=1;i<=36;++i){
      pas[i]=pas[i-1];
      for(int j=1;j<36;++j)pas[i][j]=field(pas[i][j]+pas[i-1][j-1]);
   }
   J[0][0]=1;
   for(int i:{1,10,26})for(int j=0;j<36;++j)
      J[1][j]=field(J[1][j]+pas[i][j]-pas[37-i][j]);
   for(int i=2;i<12;++i)J[i]=times(J[i-1],J[1]);
   for(int i=0;i<12;++i)for(int j=0;j<=3*i;++j)assert(J[i][j]==int(j==3*i));
   set<U> orbits;
   for(int i=0;i<37;++i){
       U w=0;for(int y:{1,10,26})w|=1ULL<<(y*i%37);orbits.insert(w);
   }
   vector<U> list{0};
   for(U v:orbits){
      int k=list.size();
      for(int i=0;i<k;++i)list.push_back(v|list[i]);
   }
   assert(list.size()==8192);
   for(U w:list){
      int s=37-2*__builtin_popcountll(w);
      if(abs(s)>21)continue;
      Fac f(w,0);
      if(!top.count(s)){int r=trie.size();trie.emplace_back();top.emplace(s,r);}
      int i=top.at(s);Labels k{};
      for(int j=0;j<12;++j){
         int u=k[j]=f.plus[3*j];assert(j||field(s)==u);
         for(int h=3*j;h<36;++h){
            f.plus[h]=field(f.plus[h]-u*J[j][h]);
            f.minus[h]=field(f.minus[h]-(j&1?-1:1)*u*J[j][h]);
         }
         if(j){
            int target=trie[i].next[u];
            if(!target){
               target=trie.size();trie.emplace_back();
               trie[i].next[u]=target;trie[i].choices.push_back(u);
            }
            i=target;
         }
         trie[i].bits=w;++trie[i].total;
      }
      assert(f.plus==Poly{}&&f.minus==Poly{}&&trie[i].total==1);
      book[s].push_back({w,k});
   }
}
int shift(int i,int r){return 9*(i/9)+(i+r)%9;}
int term(const Fac& a,const Fac& b,int d){
    int t=0;for(int j=0;j<=d;++j)t+=a.minus[j]*b.plus[d-j];return t;
}
using F=array<Fac,18>;
using Act=array<int,20>;
struct System{
   int q,h=0,t=0;
   int free[18]{},pivot[18]{};
   Act r{},d{};
   int matrix[20][38]{};
   int n=0;
   void init(int order,const F& one,const F& coeff,V regular,bool constant){
      q=order;t=int(regular.size());
      for(int k=0;k<3;++k)for(int l=0;l<5;++l){r[n]=l;d[n++]=3*q+k;}
      if(constant&&order==1)for(int l=0;l<5;++l){r[n]=l;d[n++]=7;}
      for(int j=0;j<n;++j){
         auto pair=[&](const Fac& x,const Fac& y){
             int v=term(x,y,d[j]);
             if(d[j]==7&&order==1)v+=3*term(x,y,6);
             return field(v);
         };
         for(int i:regular){
            matrix[j][i]=field(pair(coeff[i],one[shift(i,r[j])])
                  +pair(one[shift(i,9-r[j])],coeff[i]));
         }
         matrix[j][18+j]=1;
      }
      int nf=0;reverse(regular.begin(),regular.end());
      for(int i:regular){
          int j=n-1;while(j>=h&&!matrix[j][i])--j;
          if(j<h){free[nf++]=i;continue;}
          swap(matrix[h],matrix[j]);
          int inv=iv[matrix[h][i]];
          for(int& a:matrix[h])a=field(a*inv);
          for(int k=h+1;k<n;++k)if(matrix[k][i]){
              int u=matrix[k][i];for(int a=0;a<18+n;++a)
                 matrix[k][a]=field(matrix[k][a]-u*matrix[h][a]);
          }
          pivot[h++]=i;
      }
      assert(nf+h==t);
   }
   void residual(const F& total,Act& rhs)const{
      for(int k=0;k<n;++k){
         int w=0;
         for(int i=0;i<18;++i){
            const Fac& y=total[shift(i,r[k])];
            w+=term(total[i],y,d[k]);
            if(d[k]==7&&q==1)w+=3*term(total[i],y,6);
         }
         rhs[k]=field(-w);
      }
   }
   bool eliminate(const Act& rhs,Act& out)const{
      for(int i=n-1;i>=0;--i){
          int w=0;for(int l=0;l<n;++l)w+=matrix[i][18+l]*rhs[l];
          out[i]=field(w);
          if(i>=h&&out[i])return false;
      }
      return true;
   }
};

struct Search{
    int id,profile;T x{},s{},c{},loc{},value[12]{};
    bool flat=true;
    V regular,exception;
    F coeff[12],base;
    vector<U> bits[18];
    vector<Fac> candidates[18];
    System system[12];
    Act out[12]{};
    U masks[18]{};
    U tried=0,zero=0,solution=0,block=0,rate=0,unhandled=0;
    U turns[12]{},good[12]{},leaves[12]{};
    void init(){
        for(int i=0;i<18;++i){
            flat=flat&&!c[i];
            if(x[i]>=0){
                exception.push_back(i);
                for(auto& f:node[x[i]].group){
                    U w=s[i]>0?f.w:(all^f.w);
                    assert(37-2*__builtin_popcountll(w)==s[i]);
                    bits[i].push_back(w);candidates[i].emplace_back(w,c[i]);
                }
                base[i]=candidates[i][0];continue;
            }
            regular.push_back(i);loc[i]=top.at(s[i]);
            for(int j=0;j<12;++j){
                Fac& w=coeff[j][i];
                w.plus=times(J[j],pas[field(c[i])]);w.minus=times(J[j],pas[field(-c[i])]);
                if(j&1)for(auto& b:w.minus)b=field(-b);
            }
            base[i].adjust(coeff[0][i],s[i],0);
        }
        for(int j=1;j<=(flat?1:11);++j)system[j].init(j,base,coeff[j],regular,flat);
    }
    bool exclude(){
       // All exceptions on one side force the implication from the
       // one-word theorem. For a split placement, test the two cycles.
       bool any=false,next=false;
       for(int i:exception)(i<9?any:next)=true;
       if(!any||!next){++block;return true;}
       for(int side:{0,9}){
           int k=-1;for(int i=side;i<side+9;++i)if(x[i]>=0){k=i;break;}
           assert(k>=0);
           for(int i=side;i<side+9;++i)if((x[i]>=0)!=(k%3==i%3))return false;
           bool ok=false;
           for(int r:{3,6}){
               bool agree=true;
               for(int i=k;i<side+9;i+=3)for(int j=0;j<37;++j)
                   agree=agree&&((masks[i]>>(10*j%37)&1)==(masks[shift(i,r)]>>j&1));
               if(agree)ok=true;
           }
           if(!ok)return false;
       }
       ++rate;return true;
    }
    void signs(){
       ++tried;
       int v[2][9][37];
       for(int i=0;i<18;++i){
          U word=x[i]<0?trie[loc[i]].bits:masks[i];
          assert(37-2*__builtin_popcountll(word)==s[i]);
          for(int j=0;j<37;++j)v[i/9][i%9][(j+c[i])%37]=1-2*int(word>>j&1);
       }
       auto lag=[&](int t){
          int a=0;for(auto& w:v)for(int i=0;i<9;++i)for(int j=0;j<37;++j)
             a+=w[i][j]*w[(i+t)%9][(j+t)%37];
          return a;
       };
       for(int h=162;h>0;h-=9)if(lag(h)!=-2)return;
       ++zero;int bad=0;
       for(int h=1;h<=332;++h)bad+=lag(h)!=-2;
       if(!bad)++solution;
       cout<<"terminal "<<id<<' '<<bad;
       for(auto& word:v)for(auto& row:word){
          U w=0;for(int i=0;i<37;++i)if(row[i]<0)w|=U(1)<<i;
          cout<<' '<<w;
       }
       cout<<endl;
    }
    void assignments(int e,int k){
        System& t=system[e];
        T& a=value[e];
        if(k<t.t-t.h){
           int i=t.free[k];for(int v:trie[loc[i]].choices){a[i]=v;assignments(e,k+1);}
           return;
        }
        for(int i=t.h-1;i>=0;--i){
            int w=out[e][i];
            for(int u=i+1;u<t.h;++u)w-=t.matrix[i][t.pivot[u]]*a[t.pivot[u]];
            for(int u=0;u<k;++u)w-=t.matrix[i][t.free[u]]*a[t.free[u]];
            int v=t.pivot[i];a[v]=field(w);
            if(!trie[loc[v]].next[a[v]])return;
        }
        ++leaves[e];T old=loc;
        bool last=true;
        for(int i:regular){
           loc[i]=trie[loc[i]].next[a[i]];assert(loc[i]);last=last&&trie[loc[i]].total==1;
        }
        if(last)signs();
        else {
           assert(e<11);
           for(int i:regular)base[i].adjust(coeff[e][i],a[i],3*e);
           solve(e+1);
           for(int i:regular)base[i].adjust(coeff[e][i],-a[i],3*e);
        }
        loc=old;
    }
    void solve(int e){
       ++turns[e];Act rhs{};
       system[e].residual(base,rhs);
       if(!system[e].eliminate(rhs,out[e]))return;
       ++good[e];
       if(flat){
           if(!exclude()){
               ++unhandled;
               cout<<"open "<<id;
               for(int i:exception)cout<<' '<<masks[i];cout<<'\n';
           }
       }else assignments(e,0);
    }
    void vary(int n){
       if(n==int(exception.size())){solve(1);return;}
       int i=exception[n];
       for(int j=int(bits[i].size())-1;j>=0;--j){
           masks[i]=bits[i][j];base[i]=candidates[i][j];vary(n+1);
       }
    }
    void run(){
       init();vary(0);
       cout<<"run "<<id;
       for(U x:{tried,zero,solution,block,rate,unhandled})cout<<' '<<x;
       for(auto p:{turns,good,leaves})for(int i=1;i<12;++i)cout<<' '<<p[i];
       cout<<'\n';
    }
};
int main(int argc,char**argv){
   if(argc==2)return centers(argc,argv);
   assert(argc==5);rows(argv[1]);prepare();
   ifstream f(argv[2]);int p,u,v;vector<T> data;
   while(f>>p>>u>>v){
      T z;for(int& x:z)f>>x;assert(f);data.push_back(z);
   }
   assert(!data.empty());
   int lo=atoi(argv[3]),hi=atoi(argv[4]),done=0,k=0;string tag;
   while(cin>>tag&&tag=="hit"){
      Search a{};int l,r,d,m;
      cin>>a.profile>>l>>r>>d>>m;for(int& i:a.x)cin>>i;
      assert(cin);a.id=k++;
      if(a.id<lo||a.id>=hi)continue;
      a.s=data.at(a.profile);
      for(int i=1;i<9;++i){a.c[i]=((l>>(i-1))&1)*m;a.c[i+9]=((r>>(i-1))&1)*m*d%37;}
      a.run();++done;
   }
   assert(lo>=0&&hi<=k&&done==hi-lo);
   cout<<"done "<<lo<<' '<<hi<<endl;
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
