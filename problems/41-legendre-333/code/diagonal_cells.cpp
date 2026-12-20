// Test the two diagonal cubic fields. A word is represented over Z[omega]
// by a signed monomial or a zero at each of the 3*13 sites.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using V=array<int,12>;
using T=array<V,3>;
static int ix[37],gen[13];
void ensure(bool b,int line){if(!b){cerr<<"bad invariant on line "<<line<<"\n";exit(2);}}
#define need(b) ensure((b),__LINE__)
int red(int x){return ((x%3)+4)%3-1;}
int mod(int x){return (x%3+3)%3;}
V add(V a,const V& b,int s=1){for(int i=0;i<12;i++)a[i]=red(a[i]+s*b[i]);return a;}
V mul(const V& a,const V& b){
   V w{};
   for(int i=0;i<12;i++){
       int z=0;
       for(int j=1;j<37;j++)if(j!=gen[i])z+=a[ix[j]]*b[ix[(gen[i]+37-j)%37]];
       w[i]=red(z);
   }
   return w;
}
V star(V a){rotate(a.begin(),a.begin()+6,a.end());return a;}
// The zero-sum summand selected by a quadratic idempotent.
struct Half{
   V e,proj[12];int indices[6];
   vector<V> all;
   vector<V> sq[3],real,skew;
   void init(int sign){
      for(int j=0;j<12;j++)e[j]=red(1+(j%2?1:-1)*sign);
      need(star(e)==e&&mul(e,e)==e);
      vector<V> basis;
      vector<int> piv;
      for(int i=0;i<12;i++){
         V a{};a[i]=1;
         a=proj[i]=mul(a,e);
         for(int k=0;k<int(basis.size());k++)a=add(a,basis[k],-a[piv[k]]);
         int j=0;while(j<12&&!a[j])j++;
         if(j==12)continue;
         if(a[j]==-1)a=add(a,a);
         piv.push_back(j);basis.push_back(a);
      }
      need(piv.size()==6);
      copy(piv.begin(),piv.end(),indices);
      set<V> unique;
      for(int k=0;k<729;k++){
         V a{};
         for(int j=0,v=k;j<6;j++,v/=3)a=add(a,basis[j],v%3);
         unique.insert(a);all.push_back(a);
         V b=star(a);
         if(a==b)real.push_back(a);
         if(add(a,b)==V{})skew.push_back(a);
         auto n=mul(a,b);
         if(n==e)sq[1].push_back(a);
         if(add(n,e)==V{})sq[2].push_back(a);
      }
      need(unique.size()==729&&real.size()==27&&skew.size()==27&&sq[1].size()==28&&sq[2].size()==28);
   }
   vector<T> build(int scalar,int w) const {
       vector<T> data;
       if(!scalar){
           for(auto& c:all){
               if(w==0){data.push_back({c,c,c});continue;}
               // Nonzero B: the first moment summed over t forces C/B real.
               for(auto& b:sq[w])if(mul(c,star(b))==mul(b,star(c)))
                   data.push_back({c,add(c,b),add(c,b,-1)});
           }
       }else{
           for(auto& a:sq[scalar]){
              for(auto& x:real){
                  auto b=mul(a,x);
                  auto c0=add(mul(b,x),a,-w*scalar);
                  for(auto& y:skew){
                      auto c=add(mul(a,y),c0,-1);
                      data.push_back({add(a,c),add(c,b),add(c,b,-1)});
                  }
              }
           }
       }
       need(data.size()==(scalar?20412:w?756:729));
       return data;
   }
};
Half plus0,minus0;
// The two bit planes of a vector on the 36 noncentral sites.
struct Mask{
   U p=0,q=0;
   Mask operator+(const Mask& v)const{
      U a=~(p|q),b=~(v.p|v.q);
      return {(p&b)|(a&v.p)|(q&v.q),(q&b)|(a&v.q)|(p&v.p)};
   }
   Mask opp()const{return {q,p};}
   int at(int i)const{return int(p>>i&1)-int(q>>i&1);}
   void put(int i,int x){if(x>0)p|=U(1)<<i;else if(x<0)q|=U(1)<<i;}
};
static Mask pack(const T& v){
    Mask a;
    for(int j=0;j<36;j++)a.put(j,v[j/12][j%12]);
    return a;
}
// The 22 linear equations fit into two 32-bit planes.
static U neg(U a){return a<<32|a>>32;}
static U sum(U a,U b){U s=a^b;return (s&~neg(s))|neg(a&b);}
static U mult(U a,int x){return x==0?0:x==1?a:neg(a);}
static U bit(int i,int x){return mult(U(1)<<i,red(x));}
static int site(int t,int i){return i==12?36+t:12*t+i;}
static U pair0[39][39],der[39][39],wrap[39][39];
// Six groups of six letters, with 729 indices in each group.
static int address[4096];
static U diff[6][729][39],extra[2][729][13];
static void prepare(){
   ix[0]=12;
   for(int i=0,g=1;i<36;i++,g=g*2%37){gen[i%12]=g;ix[g]=i%12;}
   gen[12]=0;plus0.init(1);minus0.init(-1);
   need(mul(plus0.e,minus0.e)==V{});
   for(int k=0;k<19;k++){
      int s=k>=6,d=gen[k-6*s];
      for(int j=0;j<37;j++)for(int t=0;t<3;t++){
         int p=site(t,ix[j]),q=site((t+s)%3,ix[(j+d)%37]);
         pair0[p][q]=sum(pair0[p][q],U(1)<<k);
         if(t+s==3)wrap[p][q]=sum(wrap[p][q],U(1)<<k);
      }
   }
   for(int i=0;i<39;i++)for(int j=0;j<39;j++)der[i][j]=sum(pair0[j][i],neg(pair0[i][j]));
   fill(address,address+4096,-1);
   for(int h=0;h<729;h++){
      int k=0;
      for(int j=0,v=h;j<6;j++,v/=3){
          int x=red(v);
          if(x)k|=1<<(j+6*(x<0));
          for(int b=0;b<6;b++)for(int i=0;i<39;i++)
             diff[b][h][i]=sum(diff[b][h][i],mult(der[i][6*b+j],x));
          for(int b=0;b<2;b++)for(int i=0;i<13;i++)
             extra[b][h][i]=sum(extra[b][h][i],mult(wrap[site(2,i)][6*b+j],x));
      }
      need(address[k]<0);address[k]=h;
   }
}
struct Solve{
   U eq[22]{};
   Mask basis[22],free[36];
   int dim=0;
   void column(U a,int j){
       Mask v{U(1)<<j,0};
       while(a){
           int i=__builtin_ctz(unsigned(a|a>>32));
           bool rev=(a>>i)&1;
           if(!eq[i]){
               eq[i]=rev?a:neg(a);basis[i]=rev?v:v.opp();return;
           }
           a=sum(a,rev?neg(eq[i]):eq[i]);
           v=v+(rev?basis[i].opp():basis[i]);
       }
       free[dim++]=v;
   }
   bool right(U rhs,Mask& v)const{
       while(rhs){
           int i=__builtin_ctz(unsigned(rhs|rhs>>32));
           if(!eq[i])return false;
           bool pos=(rhs>>i)&1;
           v=v+(pos?basis[i]:basis[i].opp());
           rhs=sum(rhs,pos?neg(eq[i]):eq[i]);
       }
       return true;
   }
};
using P=array<int,2>;
static P tw(P a,int e){
    if(e==0)return a;
    if(e==1)return {-a[1],a[0]-a[1]};
    return {a[1]-a[0],-a[0]};
}
static int wt(U k){return __builtin_popcountll(k);}
static int norm(P p){return p[0]*p[0]-p[0]*p[1]+p[1]*p[1];}
static T rot(T a,int k){
    for(auto& v:a)rotate(v.begin(),v.begin()+k,v.end());
    return a;
}
static int unique_order(const T& a){
    for(int k:{3,6,9})if(rot(a,k)<a)return 0;
    return rot(a,3)==a?1:rot(a,6)==a?2:4;
}
struct Work{
   int id,M,L,h,t,g,scalar,residue,m;
   vector<array<int,3>> admitted;
   P amp,total[3],c[3],target[19];
   int central[3]{},phase[3]{},energy[3][3];
   U const0[39]{},const2[13]{},offset=0;
   int w[39]{},letters[39]{},weight;
   U plus[3],minus[3];
   I cnt[9]{};
   bool read(){
      if(!(cin>>id>>M>>L>>h>>t>>amp[0]>>amp[1]>>g))return false;
      int val=0;
      for(auto& v:total){need(bool(cin>>v[0]>>v[1]));val+=norm(v);}
      m=M;
      for(int i=0;i<3;i++){
          auto& v=c[i];need(bool(cin>>v[0]>>v[1]));
          m-=norm(v);
          central[i]=w[i+36]=red(v[0]+v[1]);
          for(int j=0;j<3;j++)if(tw(P{central[i],0},j)==v){phase[i]=j;break;}
          need(tw(P{central[i],0},phase[i])==v);
          letters[36+i]=phase[i];
          for(int j=0;j<39;j++)const0[j]=sum(const0[j],mult(der[j][i+36],central[i]));
          if(i==0)for(int j=0;j<13;j++)const2[j]=mult(wrap[site(2,j)][36],central[0]);
          for(int k=0;k<2;k++){
              need((total[i][k]-v[k])%3==0);
              total[i][k]=(total[i][k]-v[k])/3;
          }
      }
      need(m>=0&&m<=108&&m%3==0&&L==val&&L==37*M-36*t&&abs(g)==1);
      m/=3;
      residue=mod(amp[0]+amp[1]);scalar=mod(t+residue);
      for(int k=0;k<19;k++){
          if(k<6)target[k]={M-t,0};
          else{
              P a=k==18?P{0,0}:tw(amp,mod((k-6)*g));
              target[k]={h+a[0],a[1]};
          }
          offset|=bit(k,target[k][1]);
      }
      int cases;
      need(bool(cin>>cases)&&cases>0);
      for(int i=0;i<cases;i++){
          int a,b,s;
          need(bool(cin>>a>>b>>s)&&abs(s)==1);
          need(mod(a+b)==residue);
          for(int j=0;j<12;j++)need(mod(tw(P{a,b},mod(s*j))[1]-target[6+j][1])==0);
          admitted.push_back({a,b,s});
      }
      return true;
   }
   bool mask_test(Mask a){
       if(wt(a.p|a.q)!=m)return false;
       ++cnt[0];
       for(int i=0;i<3;i++){
          U block=U(4095)<<(12*i);
          plus[i]=block&a.p;minus[i]=block&a.q;
          int p=wt(plus[i]),q=wt(minus[i]),x=total[i][0],y=total[i][1];
          int d=p-q-x-y;
          if(d%3)return false;
          d/=3;
          if(p+q<abs(d)+abs(x+d)+abs(y+d))return false;
          energy[i][0]=x+d;energy[i][1]=y+d;energy[i][2]=d;
       }
       ++cnt[1];
       return true;
   }
   bool direct(Mask x){
       for(int i=0;i<36;i++)letters[i]=mod(x.at(i));
       P amplitudes[12];
       for(int k=0;k<19;k++){
           int s=k>=6,d=gen[k-6*s],a[3]{};
           for(int y=0;y<37;y++)for(int r=0;r<3;r++){
              int i=site(r,ix[y]),j=site((r+s)%3,ix[(y+d)%37]);
              int power=(letters[j]-letters[i]-(r+s==3)+3)%3;
              a[power]+=w[i]*w[j];
           }
           P v={a[0]-a[2],a[1]-a[2]};
           if(k<6||k==18){if(v!=target[k])return false;}
           else{
              v[0]-=h;amplitudes[k-6]=v;
              if(k==6&&none_of(admitted.begin(),admitted.end(),[v](const auto& d){
                 return d[0]==v[0]&&d[1]==v[1];}))return false;
           }
       }
       for(auto a:admitted){
           bool yes=true;
           for(int j=0;j<12;j++)if(tw(P{a[0],a[1]},mod(j*a[2]))!=amplitudes[j])yes=false;
           if(yes)return true;
       }
       return false;
   }
   static inline int signed_count(U a,U p,U q){return wt(a&p)-wt(a&q);}
   void leaf(Mask x){
       cnt[6]+=weight;
       for(int i=0;i<3;i++){
           if(signed_count(x.p,plus[i],minus[i])!=energy[i][1])return;
           if(signed_count(x.q,plus[i],minus[i])!=energy[i][2])return;
       }
       cnt[7]+=weight;
       if(!direct(x))return;
       cnt[8]+=weight;
       cout<<"hit "<<id<<" ";
       for(int i=0;i<39;i++)cout<<char('3'+w[i]*(letters[i]+1));
       cout<<endl;
   }
   void search(const Solve& sys,Mask x,int n){
       if(!n){leaf(x);return;}
       search(sys,x,n-1);x=x+sys.free[n-1];
       search(sys,x,n-1);search(sys,x+sys.free[n-1],n-1);
   }
   void lift(Mask mask){
       T a;
       for(int j=0;j<36;j++)a[j/12][j%12]=w[j]=mask.at(j);
       weight=unique_order(a);
       if(!weight)return;
       cnt[2]+=weight;
       int address0[6];
       for(int j=0;j<6;j++)address0[j]=address[unsigned((mask.p>>(6*j)&63)|((mask.q>>(6*j)&63)<<6))];
       U rhs=offset;
       for(int k=0;k<3;k++)rhs|=bit(19+k,energy[k][1]-energy[k][2]);
       for(int k=0;k<13;k++){
           int i=site(2,k);
           U v=sum(const2[k],sum(extra[0][address0[0]][k],extra[1][address0[1]][k]));
           rhs=sum(rhs,mult(v,w[i]));
       }
       Solve sys;
       for(int j=0;j<39;j++)if(w[j]){
           U s=const0[j];
           for(int i=0;i<6;i++)s=sum(s,diff[i][address0[i]][j]);
           if(j<36){
               s|=bit(19+j/12,1);
               sys.column(mult(s,w[j]),j);
           }else rhs=sum(rhs,mult(s,red(-w[j]*phase[j-36])));
       }
       cnt[3]=max(cnt[3],I(sys.dim));
       Mask x;
       if(sys.right(rhs,x)){
          cnt[4]+=weight;
          I scale=1;
          for(int i=0;i<sys.dim;i++)scale*=3;
          cnt[5]+=weight*scale;
          search(sys,x,sys.dim);
       }
   }
   void run(){
       auto A=plus0.build(scalar,residue),B=minus0.build(scalar,residue);
       vector<Mask> left,right;
       for(auto& a:A){
           for(int j=0;j<3;j++)for(int& x:a[j])x=red(x+central[j]);
           left.push_back(pack(a));
       }
       for(auto& b:B)right.push_back(pack(b));
       for(Mask a:left)for(Mask b:right){
           Mask x=a+b;
           if(mask_test(x))lift(x);
       }
       need(cnt[1]==cnt[2]&&cnt[5]==cnt[6]);
       cout<<"done "<<id<<" "<<m<<" "<<scalar<<" "<<residue;
       for(auto v:cnt)cout<<" "<<v;
       cout<<endl;
   }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    prepare();
    for(;;){
        Work job{};if(!job.read())break;
        auto t=clock();job.run();
        cerr<<job.id<<" "<<(clock()-t)*1./CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
