// Given one sign row with a graph action, find all projected partners
// with the order-three symmetry. The right sides need not vanish.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using F=uint32_t;
using U=uint64_t;
using T=array<int,3>;
using Margin=array<int,13>;
using Row=array<int,111>;
static constexpr int P=255297337,H=138294183;
static void need(bool b){if(!b){cerr<<"partner: failed check\n";exit(2);}}
static int cls[37],rep[12],pw[111];
static int mod(int a){return (a%3+3)%3;}
// A ternary word of length at most 16 is two disjoint sets of coordinates.
static inline F neg(F a){return (a>>16)|(a<<16);}
static inline F plus3(F a,F b){F d=a^b;return (d&~neg(d))|neg(a&b);}
static inline F trit(int i,int d){return d?1u<<(i+16*(d-1)):0;}
static inline int get(F a,int i){return int(a>>i&1)+2*int(a>>(i+16)&1);}
static inline int wt(F a){return __builtin_popcount(a);}

// Row reduction with 12 unknowns and at most 7 equations. Store
// the operation on right sides as well as a complete kernel list.
struct Reducer {
 int rank=0;
 F row[8]{},move[8]{};
 int piv[8]{};
 vector<F> kernel;
 void init(F *mat,int l){
    for(int i=0;i<l;i++){row[i]=mat[i];move[i]=1u<<i;}
    kernel.push_back(0);F skip=0;
    for(int j=0;j<12;j++){
        int r=rank;
        while(r<l&&!get(row[r],j))r++;
        if(r==l)continue;
        swap(row[rank],row[r]);swap(move[rank],move[r]);
        r=rank++;
        if(get(row[r],j)==2){row[r]=neg(row[r]);move[r]=neg(move[r]);}
        for(int i=0;i<l;i++)if(i!=r){
           int c=get(row[i],j);if(!c)continue;
           row[i]=plus3(row[i],c==2?row[r]:neg(row[r]));
           move[i]=plus3(move[i],c==2?move[r]:neg(move[r]));
        }
        skip|=1u<<j;piv[r]=j;
    }
    for(int i=0;i<12;i++)if(!(skip>>i&1)){
        F a=1u<<i;
        for(int j=0;j<rank;j++)a|=trit(piv[j],get(neg(row[j]),i));
        int n=int(kernel.size());kernel.resize(n*3);
        for(int j=0;j<n;j++){
           kernel[n+j]=plus3(kernel[j],a);
           kernel[2*n+j]=plus3(kernel[j],neg(a));
        }
    }
 }
 bool solve(F b,int l,F& ans)const{
    ans=0;F nb=neg(b);
    for(int i=0;i<l;i++){
       int u=mod(wt(move[i]&b)-wt(move[i]&nb));
       if(i<rank)ans|=trit(piv[i],u);
       else if(u)return false;
    }
    return true;
 }
};
// Six noncentral opposite pairs of orbits in r r*.
static F sq(F r){
 U lo=0,hi=0;
 for(int j=1;j<37;j++){
   int d=get(r,cls[j]);
   lo|=U(d==1)<<j;hi|=U(d==2)<<j;
 }
 F q=0;
 for(int i=0;i<6;i++){
    int b=rep[i];
    U s=(lo>>b)|(lo<<(37-b)),t=(hi>>b)|(hi<<(37-b));
    int v=__builtin_popcountll((lo&s)|(hi&t))-__builtin_popcountll((lo&t)|(hi&s));
    q|=trit(i,mod(v));
 }
 return q;
}
static void matrices(const Margin& m,Reducer& R,Reducer& Z,int& target){
 int v[37],t=0;
 for(int i=0;i<37;i++)v[i]=mod(m[cls[i]]);
 need(v[0]==1);
 for(int i=0;i<12;i++)t+=mod(m[i]);
 F a[6]{},b[7]{};
 for(int i=0;i<6;i++){
    int x[12]={},y[12]={};
    for(int k=1;k<37;k++){
        x[cls[k]]+=v[(k+rep[i])%37];
        y[cls[k]]+=v[(k+37-rep[i])%37];
    }
    for(int j=0;j<12;j++){
        a[i]|=trit(j,mod(x[j]-y[j]));
        b[i]|=trit(j,mod(x[j]+y[j]));
    }
 }
 b[6]=4095;target=mod(1-t);
 R.init(a,6);Z.init(b,7);
}

static int lag(int t,int j){return (37*t+297*j)%111;}
static int corr(const Row& v,int k){
 int c=0;for(int i=0;i<111;i++)c+=v[i]*v[(i+k)%111];return c;
}
static int eval(const Row& v){
 int64_t x=0,y=0;
 for(int i=0;i<111;i++){x+=int64_t(v[i])*pw[i];y+=int64_t(v[i])*pw[(111-i)%111];}
 return int(((x%P+P)%P)*((y%P+P)%P)%P);
}
struct Option{T letter;U x,y;};
static vector<Option> types[12][10][3][3];
static void init(){
  cls[0]=12;
  for(int i=0,j=1;i<36;i++,j=2*j%37){if(i<12)rep[i]=j;cls[j]=i%12;}
  U v=1;
  for(int i=0;i<111;i++){pw[i]=int(v);v=v*H%P;}
  need(v==1&&pw[3]!=1&&pw[37]!=1);
  for(int j=0;j<12;j++)for(int a=-3;a<=3;a+=2)
  for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
     T l={a,b,c};int64_t x=0,y=0;
     for(int i=0;i<111;i++)if(cls[i%37]==j){
         x+=int64_t(l[i%3])*pw[i];y+=int64_t(l[i%3])*pw[(111-i)%111];
     }
     int h=a+b+c;
     types[j][(h+9)/2][mod(b-c)][mod(a-h)].push_back({l,U((x%P+P)%P),U((y%P+P)%P)});
  }
}
struct Trial{
   Row A;
   Margin m;
   T totals[2];int nt=0;int number=0;
   int n=0,goal;
   U counts[7]{};
   T v[13];
   const vector<Option>* lists[12];
   void complete(int j,int a,int b,U x,U y){
       if(j==12){
          if(a||b)return;
          ++counts[4];
          if((x%P)*(y%P)%P!=U(goal))return;
          ++counts[5];
          Row q;
          for(int i=0;i<111;i++)q[i]=v[cls[i%37]][i%3];
          need(eval(q)==goal);
          for(int i=0;i<111;i++)if(corr(A,i)+corr(q,i)!=(i?-6:662))return;
          ++counts[6];
          cout<<"pair "<<number<<" ";for(int h:q)cout<<(h+3)/2;cout<<"\n";
          return;
       }
       if(abs(a)>3*(12-j)||abs(b)>3*(12-j))return;
       for(auto& l:*lists[j]){
          v[j]=l.letter;
          complete(j+1,a-l.letter[0],b-l.letter[1],x+l.x,y+l.y);
       }
   }
   void visit(F r,F z){
       ++counts[1];
       int amount=0;
       for(int j=0;j<12;j++){
           const auto& w=types[j][(m[j]+9)/2][get(r,j)][get(z,j)];
           if(w.empty())return;
           lists[j]=&w;
           for(int t:w[0].letter)amount+=abs(t)==3;
       }
       ++counts[2];
       if(amount!=n)return;
       ++counts[3];
       for(int h=0;h<nt;h++){
         T s=totals[h];
         for(int q:{-3,3}){
           int k=m[12]-1-q;
           if(abs(k)!=3)continue;
           v[12]={1,q,k};
           need((s[0]-1)%3==0&&(s[1]-q)%3==0);
           int64_t x=0,y=0;
           for(int i:{0,37,74}){
               x+=int64_t(v[12][i%3])*pw[i];y+=int64_t(v[12][i%3])*pw[(111-i)%111];
           }
           complete(0,(s[0]-1)/3,(s[1]-q)/3,(x%P+P)%P,(y%P+P)%P);
         }
       }
   }
   void run(){
       int e=0;for(int a:A)e+=a*a;
       need((662-e-127)%24==0);n=(662-e-127)/24;
       need(n>=0&&n<=17);
       goal=(668+P-eval(A))%P;
       F targetV=0,targetZ=0;
       for(int j=0;j<6;j++){
          int a=-6-corr(A,lag(1,rep[j])),b=-6-corr(A,lag(1,37-rep[j]));
          targetV|=trit(j,mod(2*(a-b)));
          targetZ|=trit(j,mod(2*(a+b)));
       }
       Reducer V,Z;int sum;
       matrices(m,V,Z,sum);
       F v0;
       if(V.solve(targetV,6,v0)){
          for(auto u:V.kernel){
             F r=plus3(v0,u);
             F rhs=plus3(sq(r),targetZ)|trit(6,sum);
             F z;
             if(!Z.solve(rhs,7,z))continue;
             ++counts[0];
             for(auto d:Z.kernel)visit(r,plus3(z,d));
          }
       }
       cout<<"tested "<<number<<" "<<n<<" "<<V.rank<<" "<<Z.rank;
       for(auto x:counts)cout<<" "<<x;cout<<endl;
   }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 int j;
 while(cin>>j){
    Trial t;t.number=j;
    string s;need(bool(cin>>s)&&s.size()==111);
    for(int i=0;i<111;i++){t.A[i]=2*(s[i]-'0')-3;need(abs(t.A[i])<=3);}
    for(int& v:t.m)need(bool(cin>>v)&&abs(v)<=9&&v%2);
    need(bool(cin>>t.nt)&&t.nt>=1&&t.nt<=2);
    for(int h=0;h<t.nt;h++)for(int& v:t.totals[h])need(bool(cin>>v));
    t.run();
 }
}
