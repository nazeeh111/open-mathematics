// Complementary requirement on the second sign word. Its individual
// correlation is even in j. Use an ordinary block at t=0 (or 1,2 for
// the untwisted case), then solve all mixed phases over F3.
#include <algorithm>
#include <array>
#include <numeric>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
using Vec=array<int,13>;
using Row=array<int,333>;
using P=array<int,9>;
using U=uint64_t;
using F=uint32_t;
static void need(bool b){if(!b){cerr<<"failed condition\n";exit(2);}}
static int red(int z){return (z%3+3)%3;}
static int sign(int x){need(x%3!=0);return (x+42)%6==1?1:-1;}
static inline F neg(F a){return (a>>16)|(a<<16);}
static inline F add(F a,F b){F c=a^b;return (c&~neg(c))|neg(a&b);}
static inline F mul(F a,int b){return b==0?0:(b==1?a:neg(a));}
static inline F pack(int j,int x){return mul(1u<<j,red(x));}
static U pow3(int n){U k=1;for(;n>0;n--)k*=3;return k;}
static int tindex(int t,int j){return t*37+j;}
static int index333(int i){return tindex(i%3,i%37);}
static int generator[12],cls[37],slot[37],serial;
struct Data{
    Vec a,q,b[3];int g;
    P x,y;
    bool read(){
        if(!(cin>>a[0]))return false;
        for(int i=1;i<13;i++)cin>>a[i];
        for(int& u:q)cin>>u;
        for(auto& w:b)for(int& u:w)cin>>u;
        cin>>g;
        for(int& u:x)cin>>u;
        for(int& u:y)cin>>u;
        need(bool(cin));
        return true;
    }
};
static Data d;
static int R[111],var[111],offset[111],n;
static V block[3];
static array<int,3> want[3];
static U ways[3];
static bool central(int t){
    int b=d.b[t][12];
    if(abs(b)==3)return true;
    need(!t||!d.g);
    int count=0;
    for(int k=0;k<3;k++)if(sign(d.y[t+3*k])==-b){offset[t*37]=k;count++;}
    return count==1;
}
static void setup(){
    n=0;
    bool fixed=false;
    fill(var,var+111,-1);fill(offset,offset+111,0);
    for(int t=0;t<3;t++){
       need(central(t));
       block[t].clear();
       for(int j=0;j<37;j++)R[tindex(t,j)]=d.b[t][cls[j]];
       for(int i=0;i<12;i++)if(abs(d.b[t][i])==1){
           int u;
           if(t&&d.g&&!fixed){u=-1;fixed=true;}
           else{u=n++;block[t].push_back(u);}
           for(int j=generator[i];;){
               int a=tindex(t,j);
               var[a]=u;offset[a]=red(slot[j]*t*d.g);
               j=j*10%37;if(j==generator[i])break;
           }
       }
    }
    if(d.g)need(fixed);
}
static int weight[37];
static void goals(int t){
    int h=0;int count[2]{};
    for(int j=0;j<12;j++){
        int a=d.b[t][j];
        h+=3*(a>0?1:-1);
        if(abs(a)==1){
           weight[var[tindex(t,generator[j])]]=a;
           count[a==1]++;
        }
    }
    auto b=d.b[t][12];
    for(int k=0;k<3;k++){
       int x=h+(abs(b)==3?b/3:(offset[t*37]==k?-b:b))-d.y[3*k+t];
       need(x%6==0);want[t][k]=x/6;
    }
    U f[13]={1};for(int i=1;i<13;i++)f[i]=f[i-1]*i;
    ways[t]=0;
    int m=count[1];
    for(int a=0;a<=m;a++)for(int b1=0;b1<=m-a;b1++){
       int c=m-a-b1;
       int r=a-want[t][0],s=b1-want[t][1],v=c-want[t][2];
       need(r+s+v==count[0]);
       if(r<0||s<0||v<0)continue;
       ways[t]+=f[m]/(f[a]*f[b1]*f[c])*(f[count[0]]/(f[r]*f[s]*f[v]));
    }
}
// Rows are linear equations L(0,j)=0 and L(1,j)=L(1,-j).
// Each mixed pair also contributes a quadratic to C(1,j)-C(1,-j).
static int lin[12][37],constant[6];
struct Term {int i,j,carry,m;};
static vector<Term> terms[6];
static void equations(){
    for(auto& a:lin)fill(a,a+37,0);
    for(int z=0;z<6;z++){
       terms[z].clear();constant[z]=0;
       for(int h=0;h<=1;h++)for(int w=1;w>=(h?-1:1);w-=2){
          int l=h*6+z;
          for(int i=0;i<111;i++){
             int j=tindex((i/37+h)%3,(i%37+37+w*generator[z])%37);
             int a=w*R[i]*R[j];
             if(abs(a)!=1){if(h)constant[z]+=a/3;continue;}
             int b=offset[j]-offset[i]-(h&&i>=74);
             lin[l][n]+=a*b;
             if(var[i]>=0)lin[l][var[i]]-=a;
             if(var[j]>=0)lin[l][var[j]]+=a;
             if(h)terms[z].push_back({var[i]+1,var[j]+1,b,-a});
          }
       }
    }
}
struct Solver{
    int s=-1,rank=0,dim=0,bc=0;
    int a[12][37]{};
    V piv,freecols;
    int mapv[36][37]{};
    U visits=0;
    void plan(int t){
        s=t;bc=int(block[s].size());
        bool part[36]={};
        for(int i:block[s])part[i]=true;
        for(int i=0;i<12;i++)for(int j=0;j<=n;j++)a[i][j]=red(lin[i][j]);
        for(int j=0;j<n;j++)if(!part[j]){
           int z=rank;
           while(z<12&&!a[z][j])z++;
           if(z==12){freecols.push_back(j);continue;}
           swap(a[rank],a[z]);
           if(a[rank][j]==2)for(int k=0;k<=n;k++)a[rank][k]=red(-a[rank][k]);
           for(int i=0;i<12;i++)if(i!=rank&&a[i][j]){
              int c=a[i][j];
              for(int k=0;k<=n;k++)a[i][k]=red(a[i][k]-c*a[rank][k]);
           }
           piv.push_back(j);rank++;
        }
        dim=int(freecols.size());
        need(bc+dim+rank==n&&dim<=24);
        visits=ways[s]*pow3(dim);
        V basis=freecols;basis.insert(basis.end(),block[s].begin(),block[s].end());
        for(int i=0;i<dim+bc;i++)mapv[basis[i]][i]=1;
        for(int i=0;i<rank;i++){
           for(int k=0;k<dim+bc;k++)mapv[piv[i]][k]=red(-a[i][basis[k]]);
           mapv[piv[i]][dim+bc]=red(-a[i][n]);
        }
    }
    bool consistent(const int* v)const{
       for(int i=rank;i<12;i++){
          int f=a[i][n];
          for(int j=0;j<bc;j++)f+=a[i][block[s][j]]*v[dim+j];
          if(f%3)return false;
       }
       return true;
    }
    void expand(const int* v,int* x)const{
        x[0]=0;
        for(int i=0;i<n;i++){
           int c=mapv[i][dim+bc];
           for(int j=0;j<dim+bc;j++)c+=mapv[i][j]*v[j];
           x[i+1]=c%3;
        }
    }
    F eval(const int* v)const{
       int x[37];expand(v,x);
       F q=0;
       for(int z=0;z<6;z++){
          int h=constant[z];
          for(auto t:terms[z]){
              int u=x[t.j]-x[t.i]+t.carry;h+=t.m*u*u;
          }
          q|=pack(z,h);
       }
       return q;
    }
    F c=0,slope[36]{},D[36][36]{};
    int x[36]{};
    U blocks=0,ok=0,examined=0,candidates=0,passed9=0,passed0=0,passed1=0;
    void poly(){
       c=eval(x);
       for(int i=0;i<dim+bc;i++){
          x[i]=1;slope[i]=add(eval(x),neg(c));x[i]=0;
       }
       for(int i=0;i<dim+bc;i++)for(int j=0;j<=i;j++){
          x[i]++;x[j]++;
          F a=add(eval(x),neg(add(c,add(slope[i],slope[j]))));
          x[i]--;x[j]--;D[i][j]=D[j][i]=a;
       }
    }
    static int corr(const Row& r,int s){
       int v=0;
       for(int i=0;i<333;i++)v+=r[i]*r[(i+s)%333];
       return v;
    }
    void direct(){
       ++candidates;
       int v[37];expand(x,v);
       int p[111];
       for(int i=0;i<111;i++)p[i]=red(offset[i]+v[var[i]+1]);
       if(!d.g){
          for(int t=0;t<3;t++)if(t!=s){
             int a=want[t][0],b=want[t][1];
             for(int j:block[t]){
                if(v[j+1]==0)a-=weight[j];
                if(v[j+1]==1)b-=weight[j];
             }
             if(a||b)return;
          }
       }
       ++passed9;
       // For h=0, equality at l=1 and 2 is exact equality of these counts.
       for(int w=0;w<6;w++){
          int z=0;
          for(int i=0;i<111;i++){
             int j=tindex(i/37,(i%37+generator[w])%37);
             int a=R[i]*R[j];
             if(abs(a)!=1)continue;
             int k=red(p[j]-p[i]);z+=a*((k==1)-(k==2));
          }
          need(z%3==0);
          if(z)return;
       }
       ++passed0;
       Row row;
       P y{};
       for(int i=0;i<333;i++){
           int j=index333(i),w=R[j];
           y[i%9]+=row[i]=abs(w)==3?w/3:((i%9)/3==p[j]?-w:w);
       }
       need(y==d.y);
       for(int i=0;i<333;i++)need(row[i]==row[i*(10+111*d.g)%333]);
       for(int i=1;i<333;i++)if(corr(row,i)!=corr(row,i*73%333))return;
       ++passed1;
       cout<<"retained "<<serial<<" ";
       for(int r:row)cout<<(r>0?'+':'-');
       cout<<"\n";
    }
    void loop(int k,F a,const F* v){
       if(!k){++examined;if(!a)direct();return;}
       int i=k-1;F w[36];
       for(int j=0;j<i;j++)w[j]=v[j];
       for(int t=0;t<3;t++){
          x[i]=t;
          loop(i,a,w);
          if(t<2){
             a=add(a,t==0?v[i]:add(v[i],D[i][i]));
             for(int j=0;j<i;j++)w[j]=add(w[j],D[i][j]);
          }
       }
    }
    // Evaluate the six quadratics on this choice of block. The remaining
    // first differences start at the resulting affine origin. A step by
    // 2 adds twice the first difference and one second difference.
    void assign(){
       ++blocks;
       if(!consistent(x))return;
       ++ok;
       F a=c,w[36];
       for(int j=0;j<dim+bc;j++)w[j]=slope[j];
       for(int i=dim;i<dim+bc;i++){
          int t=x[i];
          if(t==0)continue;
          a=add(a,t==1?w[i]:add(neg(w[i]),D[i][i]));
          for(int j=0;j<dim+bc;j++)w[j]=add(w[j],mul(D[i][j],t));
       }
       loop(dim,a,w);
    }
    void select(int k,array<int,3> target,int positive,int negative){
       if(!k){need(target[0]==0&&target[1]==0&&target[2]==0);assign();return;}
       int h=weight[block[s][k-1]];
       positive-=h==1;negative-=h==-1;
       for(int a=0;a<3;a++){
         target[a]-=h;
         bool valid=true;
         for(int j:target)if(j>positive||j< -negative)valid=false;
         if(valid){
            x[dim+k-1]=a;
            select(k-1,target,positive,negative);
         }
         target[a]+=h;
       }
    }
    void run(){
       if(visits){
          poly();
          int pos=0;
          for(int i:block[s])pos+=weight[i]==1;
          select(bc,want[s],pos,bc-pos);
       }
       need(blocks==ways[s]&&examined==ok*pow3(dim));
       cout<<"tested "<<serial<<" "<<d.g<<" "<<s<<" "<<n<<" "<<rank<<" "<<dim<<" "<<blocks
           <<" "<<ok<<" "<<examined<<" "<<candidates<<" "<<passed9<<" "<<passed0<<" "<<passed1<<endl;
    }
};
int main(int argc,char**argv){
   ios::sync_with_stdio(false);cin.tie(nullptr);
   cls[0]=12;
   for(int j=0,k=1;j<12;j++,k=k*2%37){
       generator[j]=k;
       for(int h=0,u=k;h<3;h++,u=u*10%37){cls[u]=j;slot[u]=h;}
   }
   int start=argc>1?atoi(argv[1]):0,stop=argc>2?atoi(argv[2]):1000000;
   for(serial=0;serial<stop&&d.read();serial++){
      if(serial<start)continue;
      setup();equations();
      Solver best;
      for(int i=0;i<=(d.g?0:2);i++){
          goals(i);Solver cur;cur.plan(i);
          if(!i||cur.visits<best.visits)best=cur;
      }
      best.run();
   }
}
