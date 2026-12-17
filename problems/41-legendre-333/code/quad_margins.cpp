// Complete pure 37-margins for two given orbits of Eisenstein words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
using Word=array<int,37>;
using C=array<int,19>;
using Sets=array<vector<int>,37>;
static void need(bool a){if(!a){cerr<<"margin check failed\n";exit(2);}}
static int mod(int a){return (a%3+3)%3;}
static Word cs;
static C ac(const Word& x){
    C c{};
    for(int k=0;k<=18;k++)for(int j=0;j<37;j++)c[k]+=x[j]*x[(j+k)%37];return c;
}
static int sum(const Word& x){int r=0;for(int a:x)r+=a;return r;}
static bool bounded(const C& c){
    for(int j=1;j<=18;j++){
        I v=I(1000000)*c[0];
        for(int i=1;i<=18;i++)v+=2LL*cs[i*j%37]*c[i];
        if(v>668024000)return false;
    }
    return true;
}
static Sets values[2];
static int stage,case_id;
static I total[7];
static vector<Word> outer;
static bool lead(const Word& x){
    for(int h:{10,26}){
        for(int j=1;j<=36;j++){
            int k=x[(j*h)%37];
            if(k<x[j])return false;
            if(k>x[j])break;
        }
    }
    return true;
}
struct Solver{
    // The unknown margin on the other side has the first 37 columns.
    int rows[21][75]{},n=0;
    bool known;
    Sets v,b;
    Word x{},z{},base{};
    int root[37]{};
    int cap,exact;
    int rank=0,cut=0;
    vector<int> free,pivot;
    bool prepare(const Sets& first,const Sets& other,bool fixed){
       known=fixed;v=first;b=other;
       int lower=0;
       for(int i=0;i<37;i++){
           x[i]=base[i]=v[i].front();
           z[i]=b[i].front();lower+=z[i]*z[i];
       }
       cap=650-lower;
       // At the 202-trace inputs, all entries on the second side are 1 mod 6.
       if(!known&&case_id<100)cap=min(cap,469);
       exact=known?cap:-1;
       int ord=0;
       auto form=[&](int d){
           int c=0;
           if(d<0)c=1-(d==-1?sum(x):sum(z));
           else{
               c=d?-18:650;
               for(int i=0;i<37;i++)c-=x[i]*x[(i+d)%37]+z[i]*z[(i+d)%37];
           }
           if(c%6)return false;
           int* a=rows[ord++];
           a[74]=mod(c/6);
           for(int h=0;h<2;h++){
               auto& w=h?x:z;
               auto& a0=h?v:b;
               for(int i=0;i<37;i++)if(a0[i].size()>1){
                  a[37*h+i]=(d<0?(d==h-2):mod(w[(i+d)%37]+w[(i+37-d)%37]));
               }
           }
           return true;
       };
       for(int d=-2;d<=18;d++)if(!form(d))return false;
       auto gauss=[&](int j){
          int k=rank;while(k<21&&!rows[k][j])k++;
          if(k==21)return false;
          swap(rows[k],rows[rank]);
          int u=rows[rank][j];
          for(int& a:rows[rank])a=mod(a*u);
          for(int t=0;t<21;t++)if(t!=rank&&rows[t][j]){
             int d=rows[t][j];
             for(int i=0;i<75;i++)rows[t][i]=mod(rows[t][i]-d*rows[rank][i]);
          }
          rank++;return true;
       };
       for(int j=0;j<37;j++)gauss(j);
       cut=rank;
       for(int l=4;l>=2;l--)for(int j=0;j<37;j++)if(int(v[j].size())==l){
          if(gauss(37+j))pivot.push_back(j);else free.push_back(j);
       }
       for(int j=rank;j<21;j++)if(rows[j][74])return false;
       need(int(pivot.size())==rank-cut);
       // The free variables affecting the lower bound most strongly are assigned first.
       stable_sort(free.begin(),free.end(),[&](int i,int j){return abs(x[i])<abs(x[j]);});
       for(int i=0;i<37;i++)n+=x[i]*x[i];
       for(int k=0;k<int(pivot.size());k++)root[k]=rows[cut+k][74];
       return true;
    }
    void finish(int energy,int s){
       if(s!=1||(known&&energy!=exact))return;
       total[1+3*known]++;
       if(!known){
          C c=ac(x);need(c[0]==energy);if(!bounded(c))return;
          total[2]++;
          if(lead(x)){
            total[3]++;outer.push_back(x);
            cout<<"outer "<<case_id<<" "<<energy;
            for(int z:x)cout<<" "<<z;cout<<"\n";
          }
          return;
       }
       for(int j=1;j<=18;j++){
           int a=18;
           for(int k=0;k<37;k++)a+=x[k]*x[(k+j)%37]+z[k]*z[(k+j)%37];
           if(a)return;
       }
       total[5]++;
       cout<<"solution "<<case_id;for(int a:x)cout<<" "<<a;for(int a:z)cout<<" "<<a;cout<<endl;
    }
    void decode(int k,int e,int s){
       if(e>cap)return;
       if(k==int(pivot.size())){finish(e,s);return;}
       int j=pivot[k];
       for(int a:v[j])if(!mod((a-base[j])/6-root[k])){
           x[j]=a;
           decode(k+1,e+a*a-base[j]*base[j],s+a-base[j]);
       }
    }
    void go(int k,int e,int s){
       if(e>cap)return;
       if(k==int(free.size())){
           total[known?6:0]++;
           decode(0,e,s);return;
       }
       int j=free[k];
       for(int a:v[j]){
          int en=e+a*a-base[j]*base[j];
          if(en>cap)continue;
          int t=(a-base[j])/6;
          x[j]=a;
          for(int i=0;i<int(pivot.size());i++)root[i]-=t*rows[cut+i][j+37];
          go(k+1,en,s+a-base[j]);
          for(int i=0;i<int(pivot.size());i++)root[i]+=t*rows[cut+i][j+37];
       }
    }
};
int main(){
   for(int& c:cs)need(bool(cin>>c)&&abs(c)<=1000000);
   while(cin>>case_id>>stage){
      for(auto& side:values)for(auto& s:side){
          s.clear();int n;cin>>n;need(1<=n&&n<=4);
          for(int i=0;i<n;i++){int a;cin>>a;need(abs(a)<=9&&a%2);s.push_back(a);}
          stable_sort(s.begin(),s.end(),[](int a,int b){return abs(a)<abs(b);});
          for(int a:s)need((a-s[0])%6==0);
      }
      need(bool(cin));outer.clear();fill(total,total+7,0);
      Solver a;
      if(a.prepare(values[stage],values[1-stage],false)){
           cout<<"system "<<case_id<<" "<<a.cut<<" "<<a.rank-a.cut<<" "<<a.free.size()<<" "<<a.cap<<endl;
           a.go(0,a.n,sum(a.x));
      }
      cout<<"outerdone "<<case_id;for(int i=0;i<4;i++)cout<<" "<<total[i];cout<<endl;
      for(auto& q:outer){
          Sets fixed;
          for(int i=0;i<37;i++)fixed[i].push_back(q[i]);
          Solver b;
          if(b.prepare(values[1-stage],fixed,true))b.go(0,b.n,sum(b.x));
      }
      cout<<"done "<<case_id;for(I v:total)cout<<" "<<v;cout<<endl;
   }
}
