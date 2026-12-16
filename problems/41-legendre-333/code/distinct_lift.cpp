// Test one projected row against the individual lag symmetry 112.
// Every orbit of the order-three group is allowed an independent phase.
// Row data in ordinary cyclic order on 111 sites. Digit k denotes 2k-3.
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
using Trip=array<int,111>;
using F=uint32_t;
static int mod(int a){return (a%3+3)%3;}
static void need(bool v){if(!v){cerr<<"lift check failed\n";exit(2);}}
static F neg(F u){return (u>>16)|(u<<16);}
static F plus3(F a,F b){F z=a^b;return (z&~neg(z))|neg(a&b);}
static F trit(int i,int v){return v?F(1)<<(i+(v-1)*16):0;}
static int idx(int t,int j){return t*37+j;}
static int rix(int i){return (i%3)*37+i%37;}
static int target[37],rep[12],g;
static Trip R,var,bias;
static V freevar;
static vector<V> coeff;
static int variables;
static U power3(int d){
 U p=1;for(int i=0;i<d;i++)p*=3;
 return p;
}
static void init(string s,int t){
 need(s.size()==111&&t>=0&&t<3);
 g=t;variables=0;
 var.fill(-1);bias.fill(0);
 for(int i=0;i<111;i++){
   need(s[i]>='0'&&s[i]<='3'&&s[i]==s[10*i%111]);
   R[rix(i)]=2*(s[i]-'0')-3;
 }
 need(R[0]==1&&abs(R[37])==3&&abs(R[74])==3);
 need(accumulate(R.begin(),R.end(),0)==1);
 // The mixed center at t=0 is normalized by translation. Independently
 // use multiplication by a power of 112 to fix the first mixed site at t!=0.
 bool fixed=false;
 for(int i=0,j=1;i<12;i++,j=j*2%37){
    rep[i]=j;
    for(int k=0;k<3;k++)if(abs(R[idx(k,j)])==1){
       int u=variables++;
       if(k&&!fixed){u=-1;variables--;fixed=true;}
       for(int l=0,h=j;l<3;l++,h=h*10%37){
          var[idx(k,h)]=u;bias[idx(k,h)]=mod(l*g*k);
       }
    }
 }
 need(fixed);
 for(int d=0;d<37;d++){
    int v=0;
    for(int i=0;i<111;i++){
       int h=idx((i/37+1)%3,(i%37+d)%37);
       v+=R[i]*R[h];
    }
    need(v%3==0);target[d]=v/3;
 }
}
// At each of twelve column lags the three values for row lag
// 1+3l have to be identical. Their sum is the projected correlation.
// We use the first moment and the value at l=0 modulo three.
static pair<V,F> moments(const V& v){
 int a[111];
 for(int i=0;i<111;i++)a[i]=var[i]<0?bias[i]:mod(bias[i]+v[var[i]]);
 V linear(12);
 F q=0;
 for(int k=0;k<12;k++){
    int d=rep[k],s=0,c=-target[d];
    for(int i=0;i<111;i++){
        int j=idx((i/37+1)%3,(i%37+d)%37);
        int e=R[i]*R[j];
        if(abs(e)!=1)c+=e/3;
        else {
           int b=a[j]-a[i]-(i>=74);
           s+=e*b;c-=e*b*b;
        }
    }
    linear[k]=mod(s);q|=trit(k,mod(c));
 }
 return {linear,q};
}
static bool solve(){
 coeff.assign(12,V(variables+1));
 V v(variables);
 auto zero=moments(v).first;
 for(int j=0;j<variables;j++){
    v[j]=1;auto a=moments(v).first;v[j]=0;
    for(int i=0;i<12;i++)coeff[i][j]=mod(a[i]-zero[i]);
 }
 for(int i=0;i<12;i++)coeff[i][variables]=mod(-zero[i]);
 int r=0;V piv;
 freevar.clear();
 for(int j=0;j<variables;j++){
    int i=r;
    while(i<12&&!coeff[i][j])i++;
    if(i==12){freevar.push_back(j);continue;}
    swap(coeff[i],coeff[r]);
    auto& f=coeff[r];
    if(f[j]==2)for(auto& x:f)x=mod(-x);
    for(int k=0;k<12;k++)if(k!=r&&coeff[k][j]){
        int h=coeff[k][j];
        for(int l=j;l<=variables;l++)coeff[k][l]=mod(coeff[k][l]-h*f[l]);
    }
    piv.push_back(j);r++;
 }
 for(int k=r;k<12;k++)if(coeff[k][variables])return false;
 auto M=coeff;coeff.assign(variables,V(freevar.size()+1));
 for(int j=0;j<r;j++){
    auto& row=coeff[piv[j]];
    row[0]=M[j][variables];
    for(size_t u=0;u<freevar.size();u++)row[u+1]=mod(-M[j][freevar[u]]);
 }
 for(size_t u=0;u<freevar.size();u++)coeff[freevar[u]][u+1]=1;
 return true;
}
static V point(const V& values){
 V a;
 for(auto& row:coeff)
    a.push_back(mod(row[0]+inner_product(values.begin(),values.end(),row.begin()+1,0)));
 return a;
}
static F poly(const V& u){
 auto b=moments(point(u));
 for(auto t:b.first)need(!t);
 return b.second;
}
static int corr(const V& y,int s){
 int v=0;
 for(int i=0;i<333;i++)v+=y[i]*y[(i+s)%333];
 return v;
}
static U candidates,exact,screen;
static void check(const V& u){
 candidates++;
 need(!poly(u));
 V a=point(u),x(333);
 for(int i=0;i<333;i++){
    int j=rix(i);
    int alpha=mod(bias[j]+(var[j]<0?0:a[var[j]]));
    x[i]=abs(R[j])==3?R[j]/3:R[j]*(alpha==(i%9)/3?-1:1);
 }
 need(accumulate(x.begin(),x.end(),0)==1);
 int g0=g==0?10:(g==1?121:232);
 for(int i=0;i<333;i++)need(x[i]==x[i*g0%333]);
 for(int j=0;j<111;j++)need(x[j]+x[j+111]+x[j+222]==R[rix(j)]);
 for(int i=1;i<333;i+=3)if(corr(x,i)!=target[i%37])return;
 exact++;
 auto X=V(9);
 for(int i=0;i<333;i++)X[i%9]+=x[i];
 if(inner_product(X.begin(),X.end(),X.begin(),0)>585)return;
 screen++;
 cout<<"row ";for(int v:x)cout<<(v>0?'+':'-');cout<<"\n";
}
// D[i][j] is the vector of constant second forward differences.
// The first differences change by these vectors as coordinates increase.
static F D[38][38],linear[38];
static int dim;
static V vars;
static U visited;
// Enumerate by nested ternary counting, +1 per coordinate step.
static void visit(){
 dim=int(freevar.size());
 need(dim<=36);
 vars.assign(dim,0);
 F c=poly(vars);
 for(int i=0;i<dim;i++){
    vars[i]=1;linear[i]=plus3(poly(vars),neg(c));vars[i]=0;
 }
 for(int i=0;i<dim;i++)for(int j=0;j<=i;j++){
    vars[i]++;vars[j]++;
    F q=plus3(plus3(poly(vars),neg(c)),neg(plus3(linear[i],linear[j])));
    vars[i]--;vars[j]--;D[j][i]=D[i][j]=q;
 }
 // A prefix updates only differences of smaller indices. Save one
 // difference vector per recursion depth, so the inner loop costs O(1).
 auto go=[&](auto& self,int k,F a,F* v)->void{
   if(!k){
     ++visited;
     if(!a)check(vars);
     return;
   }
   int i=k-1;
   F w[38];
   for(int j=0;j<i;j++)w[j]=v[j];
   for(int t=0;t<3;t++){
      vars[i]=t;
      self(self,i,a,w);
      if(t<2){
        a=plus3(a,t==0?v[i]:plus3(v[i],D[i][i]));
        for(int j=0;j<i;j++)w[j]=plus3(w[j],D[i][j]);
      }
   }
 };
 go(go,dim,c,linear);
 need(visited==power3(dim));
}
int main(){
 string code;
 while(cin>>code){
   for(int t=0;t<=2;t++){
      init(code,t);
      bool ok=solve();
      candidates=visited=exact=screen=0;
      if(ok)visit();
      cout<<"tested "<<code<<" "<<t<<" "<<variables<<" "<<freevar.size()<<" "<<ok<<" "<<visited<<" "<<candidates<<" "<<exact<<" "<<screen<<endl;
   }
 }
}
