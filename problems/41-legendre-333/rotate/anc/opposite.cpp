#include "affine.hpp"
using A=array<int,28>;
struct Echelon{
   A a[25]{},basis[27]{},z{};
   int r=0,n=0;
   int p[27]{},f[27]{};
   bool build(int h){
      for(int i=0;i<27;++i){
         int j=r;while(j<h&&!m(a[j][i]))++j;
         if(j==h){f[n++]=i;continue;}
         swap(a[j],a[r]);int u=m(a[r][i]);
         for(int& v:a[r])v=m(v*u);
         for(int t=0;t<h;++t)if(t!=r){
            int b=m(a[t][i]);
            if(b)for(int k=0;k<=27;++k)a[t][k]=m(a[t][k]-b*a[r][k]);
         }
         p[r++]=i;
      }
      for(int i=r;i<h;++i)if(m(a[i][27]))return false;
      for(int i=0;i<r;++i)z[p[i]]=m(-a[i][27]);
      for(int i=0;i<n;++i){
          basis[i][f[i]]=1;
          for(int j=0;j<r;++j)basis[i][p[j]]=m(-a[j][f[i]]);
      }
      return true;
   }
};
using Mask=uint32_t;
struct Bits{
   Mask a=0,b=0;
   Bits plus(Bits g)const{
       Mask h=~(a|b),k=~(g.a|g.b);
       return {(a&k)|(g.a&h)|(b&g.b),(b&k)|(g.b&h)|(a&g.a)};
   }
   Bits neg()const{return {b,a};}
   void set(int i,int x){if(x==1)a|=1u<<i;if(x==2)b|=1u<<i;}
   int get(int i)const{return (a>>i&1)+2*(b>>i&1);}
   static Bits of(const A& x){
      Bits b;for(int i=0;i<27;++i)b.set(i,x[i]);return b;
   }
};
// Two opposite triples may advance either together or in opposite directions.
// Write the slope as an even part e and an odd part o, testing disjoint supports and one overlap.
int z(Bits v){return int(v.a|v.b);}
int dot(Bits x,Bits y){
    int t=__builtin_popcount((x.a&y.a)|(x.b&y.b));
    return m(t-__builtin_popcount((x.b&y.a)|(x.a&y.b)));
}
Bits one(int j){return {1u<<j,0};}
struct Form{
    int a[27][27]{};
    Bits row[27]{};
    void add(int i,int j,int v){
       if(i<27&&j<27)a[i][j]+=v;
    }
    void seal(){
       for(int i=0;i<27;++i)for(int j=0;j<27;++j)row[i].set(j,m(a[i][j]));
    }
    Bits mul(Bits v)const{
       Bits u{};
       for(Mask t=v.a;t;t&=t-1)u=u.plus(row[__builtin_ctz(t)]);
       for(Mask t=v.b;t;t&=t-1)u=u.plus(row[__builtin_ctz(t)].neg());
       return u;
    }
    int q(Bits v)const{return dot(v,mul(v));}
};
struct State{
    Bits odd;
    Bits r[6];
    State shifted(const State& s,bool neg=false)const{
       State b{};
       b.odd=odd.plus(neg?s.odd.neg():s.odd);
       for(int j=0;j<6;++j)b.r[j]=r[j].plus(neg?s.r[j].neg():s.r[j]);
       return b;
    }
};
struct Count{
    U visited=0,only=0,mixed=0,tried=0,solutions=0,by[28]{};
    void print(int k,int n)const{
       cout<<"done "<<k<<' '<<n;
       for(U x:{visited,tried,only,mixed,solutions})cout<<' '<<x;
       for(U i:by)cout<<' '<<i;
       cout<<endl;
    }
};
struct Run{
    Base b;
    Form odd[12],even[12],cross[6];
    Echelon lo;
    int le[6][27]{};
    Bits l[27]{};
    State step[27];
    Count c;
    void setup(){
       for(int h=0;h<2;++h)for(int f=0;f<6;++f){
          int d=1<<f,g=f+6*h;
          for(int t=0;t<6;++t){
             int u=t/3*3+(t+h)%3;
             for(int j=0;j<37;++j){
                int k=(j+d)%37,r=at[j],s=at[k];
                int w=b.w[t][r]*b.w[u][s];if(w%3==0)continue;
                // Each slope difference is supported on two variables.
                int i[2]={b.ix[t][r],b.ix[u][s]};
                int o[2]={-eps37[j],eps37[k]},e[2]={-1,1};
                for(int a=0;a<2;++a)if(i[a]<27){
                   lo.a[g][i[a]]+=w*o[a];
                   if(h)le[f][i[a]]+=w*e[a];
                   for(int t1=0;t1<2;++t1){
                      odd[g].add(i[a],i[t1],w*o[a]*o[t1]);
                      even[g].add(i[a],i[t1],w*e[a]*e[t1]);
                      if(h)cross[f].add(i[a],i[t1],w*o[a]*e[t1]);
                   }
                }
             }
          }
          odd[g].seal();even[g].seal();if(h)cross[f].seal();
       }
       for(int i=0;i<27;++i)for(int j=0;j<6;++j)l[i].set(j,m(le[j][i]));
       assert(lo.build(12));
       for(int i=0;i<lo.n;++i){
          step[i].odd=Bits::of(lo.basis[i]);
          for(int f=0;f<6;++f)step[i].r[f]=cross[f].mul(step[i].odd);
       }
       cerr<<"rank "<<lo.r<<" nullity "<<lo.n<<endl;
    }
    bool extra=false;
    Bits basis[27];
    Mask s0=0,a0[6][4096]{},low[6]{},width[6]{};
    void prep(){
       int count=0;
       for(int t=0;t<6;++t){
          int w=0;for(int i=0;i<6;++i)if(b.ix[t][i]<27){assert(b.ix[t][i]==count+w);++w;}
          low[t]=count;width[t]=(1u<<w)-1;
          for(Mask p=0;p<=width[t];++p)for(Mask q=0;q<=width[t];++q)if(!(p&q)){
             Bits u{p<<count,q<<count};
             for(int i=0;i<6;++i)a0[t][p+(q<<6)]|=Mask(even[i].q(u))<<(4*i);
          }
          count+=w;
       }
       assert(count==27);
    }
    bool quick(Bits v)const{
       Mask r=s0;
       for(int t=0;t<6;++t)r+=a0[t][((v.a>>low[t])&width[t])|(((v.b>>low[t])&width[t])<<6)];
       // Test six sums independently, using 4 == 1 modulo 3.
       r=(r&0x333333)+((r>>2)&0x333333);
       r=(r&0x333333)+((r>>2)&0x333333);
       r=(r&0x333333)+((r>>2)&0x333333);
       return ((r^(r>>1))&0x111111)==0;
    }
    void check(Bits x,Bits y){
       ++c.tried;if(extra&&!quick(y))return;
       for(int h=0;h<12;++h)if((odd[h].q(x)+even[h].q(y))%3)return;
       assert(__builtin_popcount(z(x)&z(y))==int(extra));
       if(!z(y))++c.only;else ++c.mixed;
       c.solutions+=z(y)?4:2;
       cout<<"slope "<<b.k<<' '<<x.a<<' '<<x.b<<' '<<y.a<<' '<<y.b<<'\n';
    }
    // Independent signs on the two components preserve these zero tests.
    void enumerate(Bits x,int r,Bits y){
       if(!r){check(x,y);return;}
       Bits v=basis[--r];enumerate(x,r,y);enumerate(x,r,y.plus(v));
       if(z(y))enumerate(x,r,y.plus(v.neg()));
    }
    void solve(const State& x){
       ++c.visited;
       Bits left[12],right[12];
       Mask used=0;
       int n=0;
       for(Mask free=((1u<<27)-1)^z(x.odd);free;free&=free-1){
           int i=__builtin_ctz(free);
           Bits v=l[i],u=one(i);
           for(int j=0;j<6;++j)v.set(j+6,x.r[j].get(i));
           for(;;){
              if(!z(v)){basis[n++]=u;break;}
              int j=__builtin_ctz(z(v));
              if(!(used>>j&1)){
                 if(v.get(j)==2){v=v.neg();u=u.neg();}
                 left[j]=v;right[j]=u;used|=1u<<j;break;
              }
              if(v.get(j)==1){v=v.plus(left[j].neg());u=u.plus(right[j].neg());}
              else{v=v.plus(left[j]);u=u.plus(right[j]);}
           }
       }
       ++c.by[n];
       if(!extra){enumerate(x.odd,n,{});return;}
       bool init=false;
       for(Mask extended=z(x.odd);extended;extended&=extended-1){
           int i=__builtin_ctz(extended);
           Bits v=l[i],u=one(i);
           for(int j=0;j<6;++j)v.set(j+6,x.r[j].get(i));
           while(z(v)){
              int j=__builtin_ctz(z(v));
              if(!(used>>j&1))break;
              if(v.get(j)==1){v=v.plus(left[j].neg());u=u.plus(right[j].neg());}
              else{v=v.plus(left[j]);u=u.plus(right[j]);}
           }
           if(!z(v)){
              if(!init){
                 init=true;s0=0;
                 for(int j=0;j<6;++j)s0|=Mask(odd[j].q(x.odd))<<(4*j);
              }
              enumerate(x.odd,n,u);
           }
       }
    }
    void scan(int k,const State& s){
       if(!k){if(z(s.odd))solve(s);return;}
       --k;
       scan(k,s);scan(k,s.shifted(step[k]));
       if(z(s.odd))scan(k,s.shifted(step[k],true));
    }
};
int main(int argc,char**argv){
   assert(argc==3&&(atoi(argv[2])==0||atoi(argv[2])==1));
   init();
   for(int k=0;k<9;++k){
      Run r{};r.b.read(k);if(atoi(argv[1])!=k)continue;
      r.extra=bool(atoi(argv[2]));r.setup();if(r.extra)r.prep();
      r.scan(r.lo.n,{});
      U n=1;for(int i=0;i<r.lo.n;++i)n*=3;
      assert(2*r.c.visited+1==n);
      r.c.print(k,r.lo.n);
   }
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
