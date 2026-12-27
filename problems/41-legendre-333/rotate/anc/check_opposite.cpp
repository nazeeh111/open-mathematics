#include "measure.hpp"
// A second solve. Use last-coordinate pivots, retaining columns on
// the odd support to allow one exception without a second elimination.
struct Pivot{
   Vec eq[12]{};
   int piv[12]{},rank=0;
   U solve(U active){
       for(int i=0;i<12;++i){
          U a=eq[i].mask()&active;if(!a)continue;
          int j=63-__builtin_clzll(a);
          if(eq[i].at(j)<0)eq[i]=-eq[i];
          for(int k=0;k<12;++k)if(k!=i&&eq[k].at(j)){
             eq[k]=eq[k].at(j)<0?eq[k]+eq[i]:eq[k]-eq[i];
          }
          swap(eq[i],eq[rank]);piv[rank++]=j;active^=1ULL<<j;
       }
       return active;
   }
   Vec back(int v)const{
       Vec d=unit(v);
       for(int a=0;a<rank;++a)d.assign(piv[a],-eq[a].at(v));
       return d;
   }
};
struct Other {
   Model& m;
   Vec l[12]{},cross[27][6]{};
   struct Shift {
      Vec a,d[6];
      Shift operator+(const Shift& r)const{
         Shift v{};v.a=a+r.a;for(int i=0;i<6;++i)v.d[i]=d[i]+r.d[i];
         return v;
      }
   };
   Vec p[27]{};
   U partial=0,tries[2]{},sol[2]{},dims[28]{};
   vector<Shift> left,right;
   explicit Other(Model& a):m(a){}
   Vec q(Vec a,int start)const{
      Vec r{};
      for(U u=a.mask();u;u&=u-1){
         int i=lead(u);
         auto g=m.poly[start+i]+start;
         r=r+g[i];
         for(U t=(u-1)&u;t;t&=t-1){
            int j=lead(t);
            r=a.at(i)==a.at(j)?r+g[j]:r-g[j];
         }
      }
      return r;
   }
   // At first lag zero all interactions stay inside a single
   // one of the six blocks. Each nibble has sum at most 14.
   M box[6][4096]{},rad[6]{},shift[6]{};
   bool ok[4096]{};
   M packed(Vec value)const{
       M x=0;
       for(int d=0;d<6;++d)x|=M(mod(value.at(18+d)))<<(4*d);
       return x;
   }
   void init(){
       int start=0;int which[27]={};
       for(int b=0;b<6;++b){
          int n=0;
          for(int j=1;j<=32;j*=2)n+=abs(m.raw[b][j])==1;
          assert(n<=6);
          shift[b]=start;rad[b]=(1u<<n)-1;
          for(int j=0;j<n;++j)which[start+j]=b;
          for(unsigned p1=0;p1<=rad[b];++p1)for(unsigned p2=0;p2<=rad[b];++p2)if(!(p1&p2)){
              box[b][p1+64*p2]=packed(q({U(p1)<<start,U(p2)<<start},0));
          }
          start+=n;
       }
       assert(start==27);
       for(int i=0;i<27;++i)for(int j=0;j<i;++j)if(which[i]!=which[j])assert(!packed(m.poly[i][j]));
       for(int i=0;i<4096;++i)ok[i]=(i&15)%3==0&&((i>>4)&15)%3==0&&(i>>8)%3==0;
   }
   M score(Vec x)const{
       M s=0;
       for(int i=0;i<6;++i){
          unsigned k=shift[i],v=rad[i];
          s+=box[i][((x.p>>k)&v)+64*((x.n>>k)&v)];
       }
       return s;
   }
   M basecode=0;
   void join(int n,Vec x,Vec y,Vec delta,int which){
      if(!n){
         ++tries[which];
         M val=basecode+score(y);if(!ok[val&4095]||!ok[val>>12])return;
         if((delta+q(y,0)).mask())return;
         Vec z{x.p<<27|y.p,x.n<<27|y.n};
         assert(!m.eval(z).mask());
         ++sol[which];
         cout<<which<<' '<<x.p<<' '<<x.n<<' '<<y.p<<' '<<y.n<<'\n';
         return;
      }
      Vec b=p[n-1];
      join(n-1,x,y,delta,which);
      join(n-1,x,y+b,delta,which);
      join(n-1,x,y-b,delta,which);
   }
   void finish(const Shift& a,bool extra){
      Vec x=a.a;if(!x.mask()||x.at(lead(x.mask()))<0)return;
      ++partial;
      Pivot r{};
      for(int j=0;j<6;++j){r.eq[j]=l[j];r.eq[j+6]=a.d[j];}
      U avail=V^x.mask();
      U free=r.solve(avail);
      U residual=0;for(int j=r.rank;j<12;++j)residual|=r.eq[j].mask();
      assert(!(residual&avail));
      int n=0;
      for(U z=free;z;z&=z-1)p[n++]=r.back(lead(z));
      ++dims[n];
      Vec base=q(x,27);basecode=packed(base);
      join(n,x,{},base,0);
      if(extra)for(U c=x.mask()&~residual;c;c&=c-1){
         Vec e=r.back(lead(c));
         join(n,x,e,base,1);
         join(n,x,-e,base,1);
      }
   }
   void generate(vector<Shift>& a,const vector<Vec>& vs,int u,int n,Vec x){
      if(u<n){
         generate(a,vs,u+1,n,x);
         generate(a,vs,u+1,n,x+vs[u]);
         generate(a,vs,u+1,n,x-vs[u]);return;
      }
      Shift t{};t.a=x;
      for(U v=x.mask();v;v&=v-1){
         int b=lead(v);
         for(int j=0;j<6;++j)t.d[j]=t.d[j]+cross[b][j]*x.at(b);
      }
      a.push_back(t);
   }
   void search(bool extra){
      init();Pivot block{};
      for(int j=0;j<27;++j){
         for(int i=0;i<12;++i)block.eq[i].assign(j,m.linear[27+j].at(i));
         for(int i=0;i<6;++i){
            l[i].assign(j,m.linear[j].at(6+i));
            for(int v=0;v<27;++v)cross[v][i].assign(j,m.poly[j][27+v].at(24+i));
         }
      }
      vector<Vec> vs;
      for(U z=block.solve(V);z;z&=z-1)vs.push_back(block.back(lead(z)));
      assert(vs.size()==15);
      generate(left,vs,0,7,{});generate(right,vs,7,15,{});
      for(auto& u:left)for(auto& v:right)finish(u+v,extra);
      assert(2*partial+1==14348907);
      cout<<"odd "<<m.id<<' '<<partial<<' '<<tries[0]<<' '<<tries[1]<<' '<<sol[0]<<' '<<sol[1];
      for(auto i:dims)cout<<' '<<i;
      cout<<endl;
   }
};
int main(int argc,char**argv){
   assert(argc==3);
   for(int i=0;i<9;++i){
      Model m{};m.input(i);
      if(atoi(argv[1])==i){
         m.fit();Other(m).search(atoi(argv[2])==1);
         cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
      }
   }
}
