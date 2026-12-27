#include "weights.hpp"
using B=uint64_t;
struct Word {
  B a=0,b=0;
  void set(int i,int v){if(v==1)a|=B(1)<<i;if(v==2)b|=B(1)<<i;}
  int get(int i)const{return int(a>>i&1)+2*int(b>>i&1);}
  Word add(Word v)const{
     B u=~(a|b),w=~(v.a|v.b);
     return {(a&w)|(u&v.a)|(b&v.b),(b&w)|(u&v.b)|(a&v.a)};
  }
  Word neg()const{return {b,a};}
};
struct Restrict {
  B p=0,q=0;
  T need{};
  int count(B u)const{return __builtin_popcountll(u&p)-__builtin_popcountll(u&q);}
};
struct Data{
   B active=0,compatible=0,systems=0,valid=0,sizes=0,wide=0,exact=0,inner=0,solved=0,even=0;
   B rank[55]{};
   void show(int k){
      cout<<"done "<<k;
      for(B s:{active,compatible,systems,valid,sizes,wide,exact,inner,solved,even})cout<<' '<<s;
      for(B s:rank)cout<<' '<<s;
      cout<<endl;
   }
};
struct Test{
    const Base* z;const Pair* p;const Word* v;int id,num;
    Data* stats;
    int mat[43][55]{};
    int var[6][37]{},slope[6][37]{},start[6][37]{};
    Restrict test[6]{};
    B weight[6]{},zero=0;
    int used=0,n=0,fix=-1;
    Word basis[54]{},init{};
    void build(const Base& base,const Pair& profile,const Word& shifts,int i,int j,Data& st){
       z=&base;p=&profile;v=&shifts;id=i;num=j;stats=&st;++st.systems;
       for(int t=0;t<6;++t){
          int c=t==4?p->f/3:t==5?p->f%3:0;
          for(int g=0;g<37;++g){
              int l=z->ix[t][at[g]],q=l<27?2*l+(eps37[g]<0):54;
              var[t][g]=q;
              slope[t][g]=v->get(q);
              start[t][g]=g?m(depth[g]*slope[t][g]):c;
          }
          int a=0;
          for(int b=0;b<6;++b){
             int x=z->w[t][b],u=z->ix[t][b];
             if(u==27){a+=2*x;continue;}
             for(int g:{2*u,2*u+1}){
                if(v->get(g)){
                   a+=x;if(fix<0)fix=g;
                }else{
                   a+=3*x;
                   (x==1?test[used].p:test[used].q)|=B(1)<<g;
                   zero|=B(1)<<g;
                   mat[36+t][g]=x;
                }
             }
          }
          for(int r=0;r<3;++r){
             int u=(t<3?p->x:p->y)[t%3+3*r];
             int d=a+center(t,r,p->f)-u;
             assert(!(d%6));test[used].need[r]=d/6;
          }
          mat[36+t][54]=test[used].need[2]-test[used].need[1];
          if(test[used].p|test[used].q)++used;
          else assert(test[used].need==T{});
       }
       assert(fix>=0);mat[42][fix]=1;
       sort(test,test+used,[](const auto& x,const auto& y){
          return __builtin_popcountll(x.p|x.q)<__builtin_popcountll(y.p|y.q);});
       for(int h=0;h<2;++h)for(int f=0;f<(h?12:6);++f){
          int b=6*h+f;
          auto& l=mat[b];auto& q=mat[18+b];
          int d=1<<(f%6);if(f>=6)d=37-d;
          int sum=0,sq=0;
          for(int t=0;t<6;++t){
             int u=t/3*3+(t+h)%3;
             for(int i=0;i<37;++i){
                int j=(i+d)%37;
                int a=z->w[t][at[i]]*z->w[u][at[j]];if(a%3==0)continue;
                int x=var[t][i],y=var[u][j];
                int dv=slope[u][j]-slope[t][i],da=start[u][j]-start[t][i]-(t%3+h)/3;
                sum+=a*dv;sq+=a*dv*dv;
                if(x<54){l[x]-=a;q[x]-=a*dv;}
                if(y<54){l[y]+=a;q[y]+=a*dv;}
                l[54]+=a*da;q[54]+=a*dv*da;
             }
          }
          assert(!m(sum)&&!m(sq));
       }
    }
    bool solve(){
       int rank=0;
       int pivot[43],freepos[54];
       for(int a=0;a<2;++a)for(int i=53;i>=0;--i){
          if((zero>>i&1)!=B(a))continue;
          int j=rank;while(j<43&&!m(mat[j][i]))++j;
          if(j==43){freepos[n++]=i;continue;}
          swap(mat[rank],mat[j]);int h=m(mat[rank][i]);
          for(int& v:mat[rank])v=m(v*h);
          for(int t=0;t<43;++t)if(t!=rank){
             int u=m(mat[t][i]);
             if(u)for(int r=0;r<55;++r)mat[t][r]=m(mat[t][r]-u*mat[rank][r]);
          }
          pivot[rank++]=i;
       }
       for(int j=rank;j<43;++j)if(m(mat[j][54]))return false;
       assert(rank+n==54);
       ++stats->valid;++stats->rank[n];
       for(int i=0;i<rank;++i)init.set(pivot[i],m(-mat[i][54]));
       for(int i=0;i<n;++i){
          basis[i].set(freepos[i],1);
          for(int j=0;j<rank;++j)basis[i].set(pivot[j],m(-mat[j][freepos[i]]));
       }
       if(n>20){
          cout<<"wide "<<z->k<<' '<<id<<' '<<num<<' '<<n<<'\n';
          ++stats->wide;return false;
       }
       U size=1;for(int j=0;j<n;++j)size*=3;stats->sizes+=size;
       return true;
    }
    void signs(Word x){
       ++stats->exact;
       U w[18]{};
       for(int t=0;t<6;++t)for(int j=0;j<37;++j){
          int y=m(x.get(var[t][j])+start[t][j]),v=z->w[t][at[j]];
          for(int r=0;r<3;++r)if((v<0)^(abs(v)==1&&y==r))
              w[t/3*9+t%3+3*r]|=U(1)<<j;
       }
       for(int h=0;h<18;++h)assert(37-2*__builtin_popcountll(w[h])==(h<9?p->x:p->y)[h%9]);
       auto lag=[&](int s,int d){
          int n=0;
          for(int t=0;t<18;++t){
             U y=w[t/9*9+(t+s)%9];
             n+=__builtin_popcountll(w[t]&((y>>d)|(y<<(37-d))));
          }
          return n;
       };
       for(int t=18;t>=1;--t)if(lag(0,t)!=165)return;
       ++stats->inner;
       int bad=0;
       for(int s=1;s<333;++s)bad+=lag(s%9,s%37)!=165;
       if(!bad)++stats->solved;
       cout<<"hit "<<z->k<<' '<<id<<' '<<num<<' '<<bad;
       for(U y:w)cout<<' '<<y;
       cout<<endl;
    }
    void run(int t,Word x){
       if(t<n){
          auto a=basis[t];
          run(t+1,x);run(t+1,x.add(a));run(t+1,x.add(a.neg()));return;
       }
       for(int i=0;i<used;++i){
          const auto& a=test[i];
          if(a.count(x.a)!=a.need[1]||a.count(x.b)!=a.need[2])return;
       }
       signs(x);
    }
};
int main(int argc,char**argv){
   assert(argc==6);
   int extra=atoi(argv[5]);assert(extra==0||extra==1);
   init();booklet.prep();
   int k=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
   Base b[9]{};for(int i=0;i<9;++i)b[i].read(i);
   auto& def=b[k];
   vector<Word> cases;
   ifstream stream(argv[4]);
   string tag;
   while(stream>>tag&&tag=="slope"){
      int key;uint32_t a,h,c,d;stream>>key>>a>>h>>c>>d;
      assert(stream&&key==k&&!(a&h)&&!(c&d)&&__builtin_popcount((a|h)&(c|d))==extra&&(a|h));
      for(int x:{1,2})for(int y=1;y<=(c||d?2:1);++y){
         Word w;
         for(int i=0;i<27;++i){
            int u=x*((a>>i&1)+2*(h>>i&1));
            int v=y*((c>>i&1)+2*(d>>i&1));
            w.set(2*i,m(v+u));w.set(2*i+1,m(v-u));
         }
         cases.push_back(w);
      }
   }
   assert(tag=="done");
   int size,deg;
   U tried,pairs,pure,mixed,sol;
   stream>>size>>deg>>tried>>pairs>>pure>>mixed>>sol;
   assert(stream&&size==k&&sol==cases.size());
   assert(0<=lo&&lo<hi&&size_t(hi)<=cases.size());
   Data stat{};
   for(int j=lo;j<hi;++j){
      auto v=cases[j];
      int seen=0;
      int plus[6]{},minus[6]{},total[6]{},key=0;
      for(int t=0;t<6;++t){
         for(int i=0;i<6;++i){
            int q=def.ix[t][i],r=def.w[t][i];
            if(q==27){total[t]+=2*r;continue;}
            for(int u:{2*q,2*q+1}){
                if(v.get(u))total[t]+=r;
                else{
                   total[t]+=3*r;
                   if(r>0)++plus[t];else ++minus[t];
                }
            }
         }
         key=key*3+m(total[t]);
      }
      for(int h:booklet.ids[key]){
         const auto& a=booklet.z.pairs[h];bool ok=true;
         for(int t=0;t<6;++t){
            int u=plus[t],v=minus[t];
            for(int r=0;r<3;++r){
               int x=total[t]+center(t,r,a.f)-(t<3?a.x:a.y)[t%3+3*r];
               assert(x%6==0);
               if(x>0)u-=x/6;else v+=x/6;
            }
            assert(u==v);if(u<0)ok=false;
         }
         if(!ok)continue;
         ++seen;
         Test p{};p.build(def,booklet.z.pairs[h],v,j,h,stat);
         if(p.solve())p.run(0,p.init);
      }
      ++stat.active;stat.compatible+=seen>0;
   }
   stat.show(k);
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
