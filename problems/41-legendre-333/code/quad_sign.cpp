// A trit screen on the erased word at a quadratic primitive power.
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
   vector<T> data[3];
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
         unique.insert(a);
         V b=star(a);
         if(a==b)real.push_back(a);
         if(add(a,b)==V{})skew.push_back(a);
         auto n=mul(a,b);
         if(n==e)sq[1].push_back(a);
         if(add(n,e)==V{})sq[2].push_back(a);
      }
      need(unique.size()==729&&real.size()==27&&skew.size()==27&&sq[1].size()==28&&sq[2].size()==28);
      data[0].push_back(T{});
   }
   const vector<T>& build(int t){
      if(!data[t].empty())return data[t];
      // A + y B + y^2 C in the nilpotent variable (X-1)/(X+1).
      for(auto& a:sq[t]){
         vector<V> vv;for(auto& l:skew)vv.push_back(mul(a,l));
         for(auto& k:real){
            V b=mul(a,k),c0=mul(b,k);
            for(auto& r:vv){
                V c=add(r,c0,-1);
                data[t].push_back({add(a,c),add(c,b),add(c,b,-1)});
            }
         }
      }
      need(data[t].size()==20412);return data[t];
   }
};
Half plus0,minus0;
using E=array<int,18>;
vector<E> erows[3];
static void setup(){
    ix[0]=12;
    for(int i=0,g=1;i<36;i++,g=g*2%37){gen[i%12]=g;ix[g]=i%12;}
    gen[12]=0;
    plus0.init(1);minus0.init(-1);
    need(mul(plus0.e,minus0.e)==V{});
    for(int a=0;a<3;a++)for(auto& u:plus0.build(a)){
       E v{};
       for(int t=0;t<3;t++)for(int k=0;k<6;k++)v[6*t+k]=u[t][plus0.indices[k]];
       erows[a].push_back(v);
    }
}
// Nonzero modes measure the loss from treating a short orbit as if
// it had size six. Visit every orientation, with weight equal to the
// number of nonidentity stabilizers (6/k - 1 for orbit size k).
static int mode=0;
static int fixes(const T& a){
    int n=0;
    for(int i=2;i<12;i+=2){
       bool same=true;
       for(int j=0;same&&j<36;j++)
          same=a[j/12][j%12]==a[j/12][(j+i)%12];
       n+=same;
    }
    return n;
}
struct Work{
   int weight=1;
   int id,M,L,R,b,h,F,G,rv,rp;
   int U0[3][2]{},c[3]{};
   bool divided;
   int w[3][13]{},q[3][13]{},tag[3][13]{},n,energy[3][3];
   int A[40][56]{},H[40],rhs[40],len,rank;
   vector<int> free,piv;
   I all[10]{};
   int target(int s,int d)const{
       if(s)return h;
       if(d==12)return M;
       return M-(R+(d%2?b:-b))/2;
   }
   bool read(){
       if(!(cin>>id>>M>>L>>R>>b>>h))return false;
       need((R+b)%2==0&&(h==0||h==1)&&L==37*M-18*R);
       int total=0;
       for(auto& t:U0){
          need(bool(cin>>t[0]>>t[1]));
          total+=t[0]*t[0]-t[0]*t[1]+t[1]*t[1];
       }
       need(total==L);
       F=U0[0][0];G=U0[0][1];
       c[0]=h?0:1;c[1]=c[2]=-h;
       for(int t=0;t<3;t++){
          need(mod(U0[t][0]-c[t])==0&&mod(U0[t][1])==0);
          if(!h&&t)need(!U0[t][0]&&!U0[t][1]);
       }
       divided=(R+b)%3==0||(R-b)%3==0;
       if(divided&&(R+b)%3)b=-b;
       rv=mod((R-b)/2);
       rp=mod((R+b)/(divided?6:2));
       need(rv!=0&&(divided||!h));
       return true;
   }
   bool sums(){
       for(int t=0;t<3;t++){
           int z=0,x=0,y=0;
           for(int j=0;j<12;j++)z+=w[t][j];
           x=(U0[t][0]-c[t])/3;y=U0[t][1]/3;
           if((z-x-y)%3)return false;
           int v=(z-x-y)/3;
           energy[t][0]=x+v;energy[t][1]=y+v;energy[t][2]=v;
           int l=0;
           for(int i=0;i<12;i++)l+=w[t][i]!=0;
           for(int a:energy[t])l-=abs(a);
           if(l<0)return false;
       }
       return true;
   }
   bool base(const T& v){
       int m=1+h;n=0;
       for(int t=0;t<3;t++){
          for(int j=0;j<=12;j++){
             int z=red((j<12?v[t][j]:0)+c[t]);
             w[t][j]=z;
             q[t][j]=0;
             tag[t][j]=-1;
             if(z&&j<12){tag[t][j]=n++;m+=3;}
          }
       }
       if(m!=M)return false;
       all[0]+=weight;
       if(!mode)for(int k=2;k<12;k+=2){
          for(int l=0;l<36;l++){
             int t=l/12,i=l%12;
             int d=w[t][i]-w[t][(i+k)%12];
             if(d>0)return false;
             if(d<0)break;
          }
       }
       all[1]+=weight;
       if(!sums())return false;
       all[2]+=weight;return true;
   }
   // The moments of the cyclic lift are linear over F3. If a
   // component vanishes, add six more equations per row, with
   // variable right hand sides indexed by the divided component.
   void build(){
      len=rank=0;piv.clear();free.clear();
      for(auto& a:A)fill_n(a,n+19,0);
      for(int s=0;s<2;s++)for(int d=0;d<(s?13:6);d++){
         int z=0;
         for(int t=0;t<3;t++)for(int j=0;j<37;j++){
            int a=(t+s)%3,k=ix[(j+gen[d])%37],i=ix[j];
            int c=w[t][i]*w[a][k];
            if(!c)continue;
            z+=c;
            if(tag[t][i]>=0)A[len][tag[t][i]]-=c;
            if(tag[a][k]>=0)A[len][tag[a][k]]+=c;
            if(t+s==3)A[len][n]+=c;
         }
         need(mod(z-target(s,d))==0);
         len++;
      }
      for(int t=0;t<3;t++){
          for(int i=0;i<12;i++)if(w[t][i])A[len][tag[t][i]]=w[t][i];
          A[len][n]=energy[t][1]-energy[t][2];len++;
      }
      if(divided)for(int t=0;t<3;t++)for(int k=0;k<6;k++){
          for(int i=0;i<12;i++)if(w[t][i])
             A[len][tag[t][i]]=w[t][i]*plus0.proj[i][plus0.indices[k]];
          A[len][n+1+t*6+k]=1;len++;
      }
      need(len==(divided?40:22));
      int end=n+(divided?19:1);
      for(int i=0;i<len;i++)for(int j=0;j<end;j++)A[i][j]=red(A[i][j]);
      for(int j=0;j<n;j++){
          int i=rank;while(i<len&&!A[i][j])i++;
          if(i==len){free.push_back(j);continue;}
          swap(A[i],A[rank]);piv.push_back(j);
          if(A[rank][j]<0)for(int k=j;k<end;k++)A[rank][k]*=-1;
          for(int i=0;i<len;i++)if(i!=rank&&A[i][j]){
              int u=A[i][j];
              for(int k=j;k<end;k++)A[i][k]=red(A[i][k]-u*A[rank][k]);
          }
          rank++;
      }
      all[3]=max(all[3],I(n-rank));all[4]+=n-rank;
   }
   static int scalar(const E& e,const int* q){
       int c=*q++;
       for(int j=0;j<18;j++)c+=e[j]*q[j];
       return mod(c);
   }
   bool exact(){
       for(int s=0;s<2;s++)for(int d=0;d<(s?13:6);d++){
           int l[3]{};
           for(int t=0;t<3;t++)for(int j=0;j<37;j++){
              int a=(t+s)%3,k=ix[(j+gen[d])%37],i=ix[j];
              int c=w[t][i]*w[a][k];
              if(!c)continue;
              int u=(q[a][k]-q[t][i]-(t+s==3)+3)%3;
              l[u]+=c;
           }
           if(l[1]!=l[2]||l[0]-l[2]!=target(s,d))return false;
       }
       return true;
   }
   void recover(){
       all[7]+=weight;
       for(int k=0;k<rank;k++){
           int z=rhs[k];for(int i:free)z-=H[i]*A[k][i];H[piv[k]]=mod(z);
       }
       for(int t=0;t<3;t++){
           int l[3]{};
           for(int i=0;i<12;i++)if(w[t][i]){
              int v=H[tag[t][i]];q[t][i]=v;l[v]+=w[t][i];
           }
           if(l[0]!=energy[t][0]||l[1]!=energy[t][1])return;
       }
       all[8]+=weight;
       if(!exact())return;
       all[9]+=weight;
       cout<<"hit "<<id<<" ";
       for(int t=0;t<3;t++)for(int i=0;i<=12;i++)cout<<char('3'+w[t][i]*(1+q[t][i]));
       cout<<endl;
   }
   void step(int k){
       if(!k){recover();return;}
       for(int v=0;v<3;v++){H[free[k-1]]=v;step(k-1);}
   }
   void solve_divided(){
       for(int i=rank;i<len;i++)if(A[i][n]&&all_of(A[i]+n+1,A[i]+n+19,[](int x){return !x;}))return;
       vector<int> chk;
       for(int i=rank;i<len;i++)if(any_of(A[i]+n,A[i]+n+19,[](int x){return x!=0;}))chk.push_back(i);
       all[5]+=erows[rp].size();
       for(auto& x:erows[rp]){
          bool ok=true;
          for(int i:chk)if(scalar(x,A[i]+n)){ok=false;break;}
          if(!ok)continue;
          all[6]++;
          for(int i=0;i<rank;i++)rhs[i]=scalar(x,A[i]+n);
          step(int(free.size()));
       }
   }
   struct Mask{
       U a=0,b=0;
       inline Mask operator+(Mask v)const{
          U c=~(a|b),d=~(v.a|v.b);
          return {(c&v.a)|(a&d)|(b&v.b),(c&v.b)|(b&d)|(a&v.a)};
       }
       int val(int i)const{return int(a>>i&1)+2*int(b>>i&1);}
       void bit(int i,int t){if(t==1)a|=1ull<<i;if(t==2)b|=1ull<<i;}
   };
   Mask trit[36];U positive[3],negative[3];
   static int wt(U z){return __builtin_popcountll(z);}
   inline bool compatible(Mask x,int t)const{
       if(wt(x.a&positive[t])-wt(x.a&negative[t])!=energy[t][1])return false;
       return wt(x.b&positive[t])-wt(x.b&negative[t])==energy[t][2];
   }
   void point(Mask x){
       all[7]+=weight;
       if(!compatible(x,0)||!compatible(x,1)||!compatible(x,2))return;
       all[8]+=weight;
       for(int t=0;t<3;t++)for(int i=0;i<12;i++)if(w[t][i])q[t][i]=x.val(tag[t][i]);
       if(exact()){
          all[9]+=weight;
          cout<<"hit "<<id<<" ";
          for(int t=0;t<3;t++)for(int i=0;i<=12;i++)cout<<char('3'+w[t][i]*(1+q[t][i]));
          cout<<endl;
       }
   }
   void walk(int d,Mask z){
       if(!d){point(z);return;}
       walk(d-1,z);z=z+trit[d-1];
       walk(d-1,z);walk(d-1,z+trit[d-1]);
   }
   void solve(){
       for(int i=rank;i<len;i++)if(A[i][n])return;
       ++all[5];
       for(int t=0;t<3;t++){
           positive[t]=negative[t]=0;
           for(int i=0;i<12;i++)if(w[t][i]){
              (w[t][i]>0?positive[t]:negative[t])|=1ull<<tag[t][i];
           }
       }
       Mask x;
       for(int i=0;i<rank;i++)x.bit(piv[i],mod(A[i][n]));
       for(int i=0;i<int(free.size());i++){
           auto& m=trit[i];m=Mask();m.bit(free[i],1);
           for(int j=0;j<rank;j++)m.bit(piv[j],mod(-A[j][free[i]]));
       }
       walk(int(free.size()),x);
   }
   static Mask packed(const T& w,bool shift){
      Mask m;
      for(int k=0;k<3;k++)for(int j=0;j<12;j++)m.bit(12*k+j,mod(w[k][j]+(shift&&!k)));
      return m;
   }
   static bool minimal(const T& t){
      for(int k=2;k<12;k+=2)for(int j=0;j<36;j++){
          int z=t[j/12][j%12]-t[j/12][(j+k)%12];
          if(z>0)return false;
          if(z<0)break;
      }
      return true;
   }
   void lists(){
       vector<Mask> other;
       auto& plus=plus0.build(rp);
       auto& minus=minus0.build(rv);
       for(auto& u:(mode==2?minus:plus))other.push_back(packed(u,false));
       int m=(M-1)/3;
       for(auto& v:(mode==2?plus:minus))if(mode||minimal(v)){
           if(mode){weight=fixes(v);if(!weight)continue;}
           Mask lead=packed(v,true);
           for(auto& h:other){
              Mask r=lead+h;
              if(wt(r.a|r.b)!=m)continue;
              all[0]+=weight;
              bool ok=true;
              for(int t=0;t<3;t++){
                 int p=wt((r.a>>(12*t))&4095),k=wt((r.b>>(12*t))&4095);
                 int x=t?0:(F-1)/3,y=t?0:G/3;
                 if((p-k-x-y)%3){ok=false;break;}
                 int u=(p-k-x-y)/3;
                 if(p+k<abs(x+u)+abs(y+u)+abs(u)){ok=false;break;}
              }
              if(!ok)continue;
              all[1]+=weight;n=0;
              for(int t=0;t<3;t++)for(int j=0;j<=12;j++){
                  int z=(j==12?t==0:red(r.val(12*t+j)));
                  w[t][j]=z;q[t][j]=0;
                  tag[t][j]=z&&j<12?n++:-1;
              }
              need(n==m&&sums());
              all[2]+=weight;build();solve();
           }
       }
   }
   void run(){
       if(divided){
           need(mode!=2);
           for(auto& u:minus0.build(rv)){
               if(mode){weight=fixes(u);if(!weight)continue;}
               if(base(u)){build();solve_divided();}
           }
       }else lists();
       if(mode){
           cout<<"weight "<<id;
           for(int j:{0,2,7,8,9})cout<<" "<<all[j];
           cout<<endl;return;
       }
       cout<<"done "<<id;
       for(int j=0;j<10;j++)cout<<" "<<all[j];
       cout<<endl;
   }
};
int main(int argc,char** argv){
    if(argc==2)mode=atoi(argv[1]);
    need(argc<=2&&mode>=0&&mode<=2);
    setup();for(;;){Work w;if(!w.read())break;w.run();}
}
