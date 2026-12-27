#include "weights.hpp"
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
struct Record{
   U slopes=0,compatible=0,paired=0,consistent=0,even=0,trials=0,exact=0,symmetric=0,zero=0,full=0,unhandled=0;
   U rankE[28]{},rankO[28]{},rankD[28]{};
   void report(int k,int lo,int hi,int n){
       cout<<"done "<<k<<' '<<lo<<' '<<hi<<' '<<n;
       for(U x:{slopes,compatible,paired,consistent,even,trials,exact,symmetric,zero,full,unhandled})cout<<' '<<x;
       for(auto p:{rankE,rankO,rankD})for(int i=0;i<28;++i)cout<<' '<<p[i];
       cout<<endl;
   }
};
struct Filter{
    Mask plus,minus;
    int j,k;
    int sum(Mask x)const{return __builtin_popcount(x&plus)-__builtin_popcount(x&minus);}
};
struct Trial{
    const Base* b;
    const Row* v;
    const Pair* p;
    Record* rec;
    int pos,mid,freq[6][37]{},s[6][7]{};
    T req[6];
    Echelon e,o;
    Filter tests[6]{};
    Bits baseE[27],baseO[27];
    int nt=0;
    // The equations on the odd component consist of 18 fixed linear rows
    // and six further rows with coefficients affine in the even component.
    int mat[6][28][28]{};
    int proj[6][28][28]{};
    int reduced[6][28]{};
    int freeIndex[27]{},axes[6]{};
    void initialize(const Base& bb,const Row& vv,int h,int index,Record& stats){
       b=&bb;v=&vv;p=&booklet.z.pairs[h];pos=index;mid=h;rec=&stats;
       bool first=true;
       for(int t=0;t<6;++t){
          int c=t==4?p->f/3:t==5?p->f%3:0;
          freq[t][0]=c;
          for(int i=0;i<6;++i){
              int q=s[t][i]=v->v[t][i];
              int u=b->ix[t][i];
              if(q&&first){e.a[18][u]=1;first=false;}
              if(!q&&u<27){
                 e.a[19+t][u]+=2*b->w[t][i];
                 if(b->w[t][i]>0)tests[nt].plus|=1u<<u;
                 else tests[nt].minus|=1u<<u;
              }
          }
          e.a[19+t][27]=req[t][2]-req[t][1];
          if(v->zero[t]){
             tests[nt].j=req[t][1];tests[nt].k=req[t][2];++nt;
          }
          for(int j=1;j<37;++j)freq[t][j]=depth[j]*s[t][at[j]];
       }
       assert(!first);
       for(int r=0;r<=1;++r)for(int f=0;f<6;++f){
          int d=1<<f;
          int ls=0,qs=0;
          for(int t=0;t<6;++t){
             int u=3*(t/3)+(t+r)%3;
             for(int j=0;j<37;++j){
                int k=(j+d)%37,g=at[j],l=at[k];
                int w=b->w[t][g]*b->w[u][l];
                if(w%3==0)continue;
                int i=b->ix[t][g],h=b->ix[u][l],a=eps37[j],b1=eps37[k];
                int y=s[u][l]-s[t][g],z=freq[u][k]-freq[t][j]-(t%3+r)/3;
                ls+=w*y;qs+=w*y*y;
                auto even=[&](A& v,int wt){
                   v[27]+=wt*z;
                   if(i<27)v[i]-=wt;
                   if(h<27)v[h]+=wt;
                };
                auto odd=[&](A& v,int wt){
                   if(i<27)v[i]-=a*wt;
                   if(h<27)v[h]+=b1*wt;
                };
                even(e.a[6+6*r+f],w*y);
                odd(o.a[6*r+f],w);
                if(!r)continue;
                even(e.a[f],w);
                odd(o.a[12+f],w*y);
                // The coefficient of o for the odd part of Q at shift 1.
                auto update=[&](int col,int wt){
                   if(i<27)mat[f][col][i]-=a*wt;
                   if(h<27)mat[f][col][h]+=b1*wt;
                };
                update(27,w*z);
                if(i<27)update(i,-w);
                if(h<27)update(h,w);
             }
          }
          assert(ls%3==0&&qs%3==0);
       }
    }
    void signedTest(Bits t,Bits u){
        ++rec->exact;
        if(!(u.a|u.b))++rec->symmetric;
        U w[18]{};
        for(int r=0;r<6;++r)for(int j=0;j<37;++j){
           int a=b->w[r][at[j]],i=b->ix[r][at[j]];
           int h=m(freq[r][j]+t.get(i)+eps37[j]*u.get(i));
           for(int k=0;k<3;++k)if((a<0)^(abs(a)==1&&h==k))w[9*(r/3)+r%3+3*k]|=U(1)<<j;
        }
        for(int j=0;j<18;++j)assert(37-2*__builtin_popcountll(w[j])==(j<9?p->x:p->y)[j%9]);
        auto fail=[&](int r,int d){
           int n=0;
           for(int t=0;t<18;++t){
              U q=w[(t+r)%9+9*(t/9)];
              n+=__builtin_popcountll(w[t]^(((q>>d)|(q<<(37-d)))&((U(1)<<37)-1)));
           }
           return n!=334;
        };
        for(int j=1;j<=18;++j)if(fail(0,j))return;
        ++rec->zero;
        int wrong=0;
        for(int i=1;i<=332;++i)wrong+=fail(i%9,i%37);
        if(!wrong)++rec->full;
        cout<<"hit "<<b->k<<' '<<pos<<' '<<mid<<' '<<wrong;
        for(U x:w)cout<<' '<<x;
        cout<<'\n';
    }
    void choose(int q,int n,Bits t,Bits u){
       if(q<n){
          auto g=baseO[q];
          choose(q+1,n,t,u);choose(q+1,n,t,u.plus(g));choose(q+1,n,t,u.plus(g.neg()));return;
       }
       // A pair at an involution orbit has positions E+O and E-O.
       // When O is nonzero these are precisely the two positions other than E.
       ++rec->trials;Mask y=u.a|u.b;
       for(int i=0;i<nt;++i){
          auto& h=tests[i];int l=h.sum(y);
          if(l+2*h.sum(t.a)-3*h.sum(t.a&y)!=h.j||l+2*h.sum(t.b)-3*h.sum(t.b&y)!=h.k)return;
       }
       signedTest(t,u);
    }
    void last(Bits a){
       ++rec->even;
       for(int j=0;j<6;++j)for(int r=0;r<o.n;++r){
           int v=proj[j][27][r];
           for(int i=0;i<27;++i)v+=proj[j][i][r]*a.get(i);
           reduced[j][r]=m(v);
       }
       int h=0,n=0;
       for(int i=0;i<o.n;++i){
          int q=h;while(q<6&&!reduced[q][i])++q;
          if(q==6){freeIndex[n++]=i;continue;}
          swap(reduced[h],reduced[q]);
          if(reduced[h][i]==2)for(int r=0;r<o.n;++r)reduced[h][r]=m(-reduced[h][r]);
          for(int j=0;j<6;++j)if(j!=h&&reduced[j][i]){
             int v=reduced[j][i];
             for(int r=0;r<o.n;++r)reduced[j][r]=m(reduced[j][r]-v*reduced[h][r]);
          }
          axes[h++]=i;
       }
       ++rec->rankD[n];
       for(int i=0;i<n;++i){
          int z=freeIndex[i];baseO[i]=Bits{};
          for(int j=0;j<27;++j){
             int u=o.basis[z][j];
             for(int k=0;k<h;++k)u-=o.basis[axes[k]][j]*reduced[k][z];
             baseO[i].set(j,m(u));
          }
       }
       choose(0,n,a,{});
    }
    void visit(int j,Bits z){
       if(j==e.n){last(z);return;}
       auto u=baseE[j];
       visit(j+1,z);visit(j+1,z.plus(u));visit(j+1,z.plus(u.neg()));
    }
    void run(){
       ++rec->paired;
       if(!e.build(25))return;
       ++rec->consistent;assert(o.build(18));
       ++rec->rankE[e.n];++rec->rankO[o.n];
       if(e.n>8||o.n>13){
          cout<<"wide "<<b->k<<' '<<pos<<' '<<mid<<' '<<e.n<<' '<<o.n<<'\n';++rec->unhandled;return;
       }
       for(int i=0;i<e.n;++i)baseE[i]=Bits::of(e.basis[i]);
       for(int j=0;j<6;++j)for(int i=0;i<28;++i)for(int r=0;r<o.n;++r){
          int c=0;
          for(int t=0;t<27;++t)c+=mat[j][i][t]*o.basis[r][t];
          proj[j][i][r]=m(c);
       }
       visit(0,Bits::of(e.z));
    }
};
int main(int argc,char**argv){
   assert(argc==5);init();booklet.prep();
   assert(booklet.z.pairs.size()==18974);
   int k=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
   Base a[9]{};
   for(int i=0;i<9;++i)a[i].read(i);
   auto& b=a[k];
   ifstream f(argv[4]);U v;
   int i=-1;
   Record z{};
   while(f>>v){
      ++i;if(i<lo||i>=hi||v==0)continue;
      ++z.slopes;
      Row r{};r.recover(b,v);int good=0;
      for(int h:booklet.ids[r.key]){
         Trial t{};
         if(!r.valid(b,h,t.req))continue;
         ++good;
         t.initialize(b,r,h,i,z);t.run();
      }
      z.compatible+=good>0;
   }
   assert(lo>=0&&lo<hi&&hi<=i+1);
   z.report(k,lo,hi,i+1);
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
