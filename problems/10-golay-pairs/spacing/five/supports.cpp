// Supports of ternary channels C and D and the directed cyclic constraint.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
using Bits=uint64_t;
using Count=uint64_t;
inline Bits ones(int n){assert(0<=n&&n<64);return (Bits(1)<<n)-1;}
inline Bits reverse_bits(Bits v,int n){
    Bits t=0;
    for(int k=0;k<n;k++){t=t*2+(v&1);v>>=1;}
    assert(!v);return t;
}
int sign(Bits x,Bits m,int i){return int(x>>i&1)-2*int(m>>i&1);}
using Digits=vector<int>;
void trim(Digits& v){while(!v.empty()&&v.back()==0)v.pop_back();}
Digits divmod5(Digits a,Digits b,bool quo){
    int inv[5]={0,1,3,2,4};trim(a);trim(b);assert(!b.empty());
    if(a.size()<b.size())return quo?Digits{}:a;
    Digits q(a.size()-b.size()+1);
    while(a.size()>=b.size()){
        int at=a.size()-b.size(),f=a.back()*inv[b.back()]%5;
        q[at]=f;
        for(int k=0;k<(int)b.size();k++)a[at+k]=(a[at+k]+20-b[k]*f)%5;
        trim(a);
    }
    return quo?q:a;
}
Digits gcd5(Digits a,Digits b){
    while(!b.empty()){Digits c=divmod5(a,b,false);a=b;b=c;}
    int inv[5]={0,1,3,2,4},f=inv[a.front()];for(auto &w:a)w=w*f%5;
    return a;
}
set<Digits> inputs;
void read_words(int maxdegree){
    string z;
    int next=7; Count num=0;
    while(cin>>z){
        if(z=="group"){
            int d;Count nodes,leaves,accepted;
            cin>>d>>nodes>>leaves>>accepted;
            assert(cin && d==next && num==accepted && nodes>0 && leaves>=accepted);
            next++;num=0;continue;
        }
        assert(z=="pair");
        int d,w;Bits a,b,m,n;
        cin>>d>>w>>a>>b>>m>>n;assert(cin&&d==next&&d<=maxdegree&&w==15);
        num++;
        assert(a<=ones(d+1)&&b<=ones(d+1)&&(m&~a)==0&&(n&~b)==0);
        assert((a&b&1)&&!((m|n)&1)&&(a&b)>>d&&!(m>>d)&&(n>>d));
        assert(__builtin_popcountll(a)+__builtin_popcountll(b)==15);

        Digits p,q;
        for(int j=0;j<=d;j++){
            p.push_back((5+sign(a,m,j))%5);
            q.push_back((5+sign(b,n,j))%5);
        }
        auto t=gcd5(p,q),P=divmod5(p,t,true),Q=divmod5(q,t,true);
        assert(P.size()==Q.size()&&P.front()==1&&Q.front()==1);
        assert(P.back()+Q.back()==5&&abs(P.back()-Q.back())==1);
        for(int j=0;j<(int)P.size();j++)assert((P[j]*Q.back())%5==Q[P.size()-1-j]);
        for(int j=0;j<=d;j++){
            int t=0;
            for(int k=j;k<=d;k++)t+=p[k]*p[k-j]+q[k]*q[k-j];
            assert(t%5==0);
        }
        inputs.insert(P);inputs.insert(Q);
    }
    assert(cin.eof()&&next==maxdegree+1&&!num);
}

void read_anchors(){
   string a,b;
   while(cin>>a>>b){
      assert(a.size()==b.size()&&a[0]=='1'&&b[0]=='1'&&a.back()=='1'&&b.back()=='4');
      Digits p,q;
      for(char x:a)p.push_back(x-'0');
      for(char x:b)q.push_back(x-'0');
      auto t=gcd5(p,q),P=divmod5(p,t,true),Q=divmod5(q,t,true);
      assert(P.size()==Q.size()&&abs(P.back()-Q.back())==1);
      for(int k=0;k<int(P.size());k++)assert(P[k]*Q.back()%5==Q[P.size()-1-k]);
      inputs.insert(P);inputs.insert(Q);
   }
   assert(cin.eof());
}
using Mask=Bits;
inline int pop(Mask x){return __builtin_popcountll(x);}
int width(Mask x){return x?64-__builtin_clzll(x):0;}
int red(int x){return (x%5+5)%5;}
struct Bit{
    int f; int y, x;
};
struct Tuples{
  int n=0;
  Bit at[3];
};
Tuples table[5][5][3];
void prep(){
   for(int p=0;p<5;p++)for(int q=0;q<5;q++)for(int x:{0,1,4}){
       int c=red(x-p),y=red(q+c);
       if(y==2||y==3)continue;
       for(int opt:{0,1,2})if(opt==2||opt==!!x){
           auto& t=table[p][q][opt];
           t.at[t.n++]={c,!!y,!!x};
       }
   }
}
struct State{
   int s[40]{};
   Mask x=0,y=0;
};
struct Book{
  int p[40]{},q[40]{},f=0;
  map<Mask,vector<Mask>> cache;
  vector<Mask> fix;
  Count ncalls=0, fcalls=0, ntails=0,ftails=0,queries=0;
  void load(const Digits& P){
     f=P.size()-1;
     for(int j=0;j<=f;j++){
        p[j]=P[j];q[j]=(P[f-j]*(5-P[f]))%5;
     }
     assert(p[0]==1&&q[0]==1);
  }
  const Tuples& step(const State& v,int i,int opt=2)const{
     int a=0,b=0;
     for(int j=1;j<=min(f,i);j++){
        a+=p[j]*v.s[i-j];b+=q[j]*v.s[i-j];
     }
     return table[a%5][b%5][opt];
  }
  bool tail(const int *v,int m,Mask& x,Mask& y)const{
     for(int i=m;i<m+f;i++){
        int a=0,b=0;
        for(int j=i-m+1;j<=min(f,i);j++){
           a+=p[j]*v[i-j];b+=q[j]*v[i-j];
        }
        a%=5;b%=5;
        if(a==2||a==3||b==2||b==3)return false;
        if(a)x|=Mask(1)<<i;
        if(b)y|=Mask(1)<<i;
     }
     return true;
  }
  void filt(Mask x,Mask y,State& V,int i,int m,vector<Mask>& out){
    ++ncalls;
    auto &t=step(V,i,(x>>i)&1);
    for(int a=0;a<t.n;a++){
       auto r=t.at[a];Mask w=y|(Mask(r.y)<<i);
       V.s[i]=r.f;
       if(i+1==m){
          if(r.f!=2&&r.f!=3)continue;
          ++ntails;
          Mask u=x&ones(m);
          if(!tail(V.s,m,u,w)||u!=x)continue;
          assert((pop(x)+pop(w))%5==0);
          if(pop(x)+pop(w)<15)continue;
          out.push_back(w);
       }else filt(x,w,V,i+1,m,out);
    }
  }
  const vector<Mask>& options(Mask x){
      assert(x&1);
      auto [it,inserted]=cache.try_emplace(x);
      if(inserted){
        ++queries;
        int m=width(x)-f;
        if(m>=2){
           State V;V.s[0]=1;
           filt(x,1,V,1,m,it->second);
           auto& v=it->second;
           sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        }
      }
      return it->second;
  }
  // Generate centered supports by extending the normalized multiplier
  // simultaneously from both ends.
  void grow(int i,State& L,State& R,Mask lx,Mask ly,int limit){
      ++fcalls;
      // assemble length 2*i or 2*i-1 from two prefixes of length i
      for(int m:{2*i-1,2*i}){
         if(m<2||m>limit)continue;
         for(int e:{2,3}){
           if(m%2&&L.s[i-1]!=R.s[i-1]*e%5)continue;
           ftails++;
           int v[40];
           for(int j=0;j<i;j++)v[j]=L.s[j];
           for(int j=i;j<m;j++)v[j]=R.s[m-1-j]*e%5;
           // Check the gap between the known left and right output blocks.
           Mask x=lx,y=ly;bool ok=true;
           for(int a=i;a<m+f-i;a++){
             int u=0,w=0;
             for(int j=max(0,a+1-m);j<=min(f,a);j++){
               u+=p[j]*v[a-j];w+=q[j]*v[a-j];
             }
             u%=5;w%=5;
             if(u==2||u==3||w==2||w==3){ok=false;break;}
             if(u)x|=Mask(1)<<a;
             if(w)y|=Mask(1)<<a;
           }
           if(!ok)continue;
           x|=reverse_bits(ly,m+f);
           y|=reverse_bits(lx,m+f);
           if(x!=reverse_bits(y,m+f))continue;
           assert(pop(x)%5==0);
           // A fixed class contributes pop(x) to the projected half-norm.
           if(pop(x)>=15)fix.push_back(x);
         }
      }
      if(i*2>=limit)return;
      auto &l=step(L,i),&r=step(R,i);
      for(int a=0;a<l.n;a++)for(int b=0;b<r.n;b++){
         auto x=l.at[a],y=r.at[b];
         if(x.x!=y.x||x.y!=y.y)continue;
         L.s[i]=x.f; R.s[i]=y.f;
         grow(i+1,L,R,lx|(Mask(x.x)<<i),ly|(Mask(x.y)<<i),limit);
      }
  }
  void init(){
     State x,y;x.s[0]=y.s[0]=1;
     grow(1,x,y,1,1,34-f);
     sort(fix.begin(),fix.end());fix.erase(unique(fix.begin(),fix.end()),fix.end());
  }
};
struct Trial{
   int s,n=170,h=5,len[5],R[5],M[5],need[5],j0;
   Count visits=0,starts=0,closed=0;
   bool fits(int j,Mask x)const{
      return x<=ones(len[j])&&(x&ones(need[j]))==ones(need[j]);
   }
   bool walk(Book& c,int j,Mask x,int seen){
      ++visits;
      int k=R[j];Mask y=ones(34)^reverse_bits(x,34);
      if(k==j){assert(seen==5);return x==y;}
      if(!fits(k,y))return false;
      int b=M[k];
      if(!y)return fits(b,0)&&walk(c,b,0,seen+2);
      int t=__builtin_ctzll(y);
      for(auto z:c.options(y>>t)){
          Mask a=reverse_bits(z<<t,len[k]);
          if(fits(b,a)&&walk(c,b,a,seen+2))return true;
      }
      return false;
   }
   void init(int ss){
      s=ss;j0=-1;
      for(int j=0;j<5;j++){
         len[j]=(170-s+4-j)/5;R[j]=4-j;M[j]=(169-s-j)%5;need[j]=(s+4-j)/5;
         if(M[j]==j)j0=j;
      }
      assert(j0>=0);
   }
   void process(Book& c){
      if(len[0]<c.f+2)return;
      if(fits(j0,0)&&walk(c,j0,0,1)){
         closed++;cout<<"hit "<<s<<' ';for(int i=0;i<=c.f;i++)cout<<c.p[i];cout<<" zero\n";return;
      }
      for(auto x:c.fix){
         int slack=len[j0]-width(x);
         if(slack<0)break;
         if(slack%2)continue;
         x<<=slack/2;
         if(!fits(j0,x))continue;
         starts++;
         if(walk(c,j0,x,1)){
            closed++;cout<<"hit "<<s<<' ';for(int i=0;i<=c.f;i++)cout<<c.p[i];cout<<' '<<x<<'\n';return;
         }
      }
   }
};
int main(int argc,char**argv){
  if(argc!=2)return 2;
  string mode=argv[1];
  if(mode=="seeds")read_words(33);
  else if(mode=="anchors")read_anchors();
  else return 2;
  cerr<<"ratios "<<inputs.size()<<endl;
  prep();vector<Trial> jobs;
  for(int i=1;i<=85;i++)if(i%5){jobs.emplace_back();jobs.back().init(i);}
  int count=0,small=0;map<int,int> skipped;
  Count edges=0,starts=0,visits=0,closed=0,act=0,nc=0,fc=0,ft=0,nt=0;
  Count considered=0;
  for(auto& p:inputs){
     ++considered;
     if(p.size()==2){small++;continue;}

     int g=0;for(int i=1;i<(int)p.size();i++)if(p[i])g=gcd(g,i);
     if(g>1){skipped[g]++; continue;}
     Book c;c.load(p);c.init();
     edges+=c.fix.size();
     for(auto& t:jobs)t.process(c);
     act+=c.queries;nc+=c.ncalls;fc+=c.fcalls;ft+=c.ftails;nt+=c.ntails;
     count++;
     if(count<=10||count%1000==0)cerr<<count<<" degree "<<c.f<<" fix "<<edges<<" query "<<act<<" calls "<<nc<<" "<<fc<<" tails "<<nt<<" "<<ft<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
  for(auto [g,k]:skipped)cout<<"multiple "<<g<<" "<<k<<"\n";
  for(auto& t:jobs){starts+=t.starts;visits+=t.visits;closed+=t.closed;}
  cout<<"end "<<count<<" small "<<small<<" fix "<<edges<<" query "<<act<<" calls "<<nc<<' '<<fc<<" tails "<<nt<<' '<<ft<<" starts "<<starts<<" visits "<<visits<<" closed "<<closed<<endl;
  assert(considered==inputs.size());
  return (closed||!cout.flush())?1:0;
  cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
