// Independent low-coefficient normalization for quadratics on the circle.
// Multiply as polynomials, use Euler's criterion and compute an independent
// circle generator by a rational parametrization.
#include <array>
#include <cmath>
#include <string>
#include <queue>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
using U=uint64_t;
using D=int64_t;
constexpr int N=333,K=1331;
static void test(bool b){if(!b)abort();}
struct Field{
    int x[3];
    Field(int k=0):x{k%11,k/11%11,k/121}{}
    int value()const{return x[0]+11*x[1]+121*x[2];}
    Field operator+(Field w)const{
        for(int i=0;i<3;i++)w.x[i]=(x[i]+w.x[i])%11;
        return w;
    }
    Field operator-()const{
        Field w;
        for(int i=0;i<3;i++)w.x[i]=(11-x[i])%11;
        return w;
    }
    Field operator*(Field w)const{
        int r[5]{};
        for(int i=0;i<=2;i++)for(int j=0;j<=2;j++)r[i+j]+=x[i]*w.x[j];
        for(int i=4;i>2;i--){
            r[i-3]-=4*r[i];
            r[i-2]-=r[i];
        }
        Field v;
        for(int i=0;i<3;i++)v.x[i]=(r[i]%11+11)%11;
        return v;
    }
    Field power(int n)const{
        Field a=1,b=*this;
        for(;n;n>>=1,b=b*b)if(n&1)a=a*b;
        return a;
    }
};
struct E{
    Field u,v;
    E operator*(E z)const{return {u*z.u+ -(v*z.v),u*z.v+v*z.u};}
    bool one()const{return u.value()==1&&!v.value();}
};
static E pt[N+1];
static int sq[K],tau[K],anti[K],op[K],C[N];
static uint16_t add[K][K],p1[K][N],p2[K][N],linear[3][N];
static signed char sign2[K][K];
struct Count{U one,two;};
static Count values[121][K];
static void field(){
    for(int r=0;r<K;r++){
        Field c(r);
        tau[r]=c.power(11).value();anti[r]=(-c.power(11)).value();op[r]=(-c).value();
        int a=c.power(665).value();
        test((a==0)==(r==0) && (a==0||a==1||a==10));
        sq[r]=a==10?-1:a;
        for(int j=0;j<K;j++)add[r][j]=(c+Field(j)).value();
    }
    test(sq[2]==-1);
    for(int r=0;r<K;r++)for(int j=0;j<K;j++){
        int c=sq[add[r][j]];
        sign2[r][j]=c;
        if(c<0){
            auto& p=values[r%121][j];
            if(r<726)p.one|=U(2)<<(8*(r/121));
            else p.two|=U(2)<<(8*(r/121-6));
        }
    }
    pt[0]={1,0};
    for(int r=1;r<K;r++){
        Field v(r),w=v*v,b=(Field(1)+w).power(K-2);
        E g{(Field(1)+ -w)*b,(v+v)*b};
        for(int i=1;i<=N;i++)pt[i]=pt[i-1]*g;
        if(pt[N].one()&&!pt[111].one()&&!pt[9].one())break;
    }
    test(pt[N].one()&&!pt[111].one()&&!pt[9].one());
    for(int i=0;i<N;i++){
        E z=pt[i],d=pt[2*i%N];
        test((z.u*z.u+z.v*z.v).value()==1);
        for(int j=0;j<K;j++){
            p1[j][i]=(d.u*Field(j)).value();p2[j][i]=(d.v*Field(j)).value();
        }
        linear[0][i]=z.u.value();
        linear[1][i]=z.v.value();
        linear[2][i]=(z.u+ -z.v).value();
    }
}
struct Label{int t,x,y,d;};
static bool keep[3][7][K];
static vector<Label> orbit(){
    vector<Label> reps;
    for(int t:{2,1,0}){
        auto left=[&](int u){return t==0?tau[u]:t==1?anti[u]:tau[tau[u]];};
        auto right=[&](int v){return t==0?anti[v]:t==1?tau[v]:tau[tau[v]];};
        vector<uint8_t> done(K*K);
        int order=t==2?3:6;
        for(int a=K*K-1;a>=0;a--)if(!done[a]){
            int d=0,b=a;
            do{
                test(!done[b]);done[b]=1;++d;b=K*left(b/K)+right(b%K);
            }while(b!=a);
            test(order%d==0);reps.push_back({t,a/K,a%K,d});
        }
        for(int d=1;d<=order;d++)if(order%d==0){
            vector<uint8_t> v(K);
            for(int a=K-1;a>=0;a--)if(!v[a]){
                keep[t][d][a]=true;
                int b=a;
                do{
                    v[b]=1;
                    for(int k=0;k<d;k++)b=left(b);
                }while(b!=a);
            }
        }
    }
    return reps;
}

// The two coordinates are twice the sum of the negatives' cosines and
// twice the sum of their differences of cosines at +/- 120 degrees.
constexpr int blocks=48;
constexpr int N1=25847000;
struct Complex{int x,y;D norm()const{return 3*D(x)*x+D(y)*y;}};
struct Group{int x[4],y[4];};
static Group prec[42][blocks][128];
static Complex delta[166][N];
static D bound[6];
static unsigned char reach[112][112][112]; // minimum flips
static void tables(){
    int input;test(bool(cin>>input)&&input==25846028);
    for(int& a:C)test(bool(cin>>a)&&abs(a)<=1000000);
    for(int k=0;k<=5;++k)bound[k]=3*D(N1+2000000*k)*(N1+2000000*k);
    for(int d=0;d<166;d++)for(int i=0;i<N;++i){
        int u=(166-d)*i%N;
        delta[d][i]={2*C[u],2*(C[(u+222)%N]-C[(u+111)%N])};
    }
    for(int j=0;j<blocks;j++)for(int n=1;n<128;++n)for(int k=0;k<42;++k){
        int i=7*j+__builtin_ctz(n);auto& a=prec[k][j][n];
        a=prec[k][j][n&(n-1)];if(i>=N)continue;
        for(int r=0;r<4&&4*k+r<166;++r){
            auto b=delta[4*k+r][i];
            a.x[r]+=b.x;a.y[r]+=b.y;
        }
    }
    queue<array<int,3>> q;
    for(auto& a:reach)for(auto& b:a)for(auto& c:b)c=9;
    for(int a=45;a<=66;++a)for(int b=45;b<=66;++b)for(int c=45;c<=66;++c){
       int n=a+b+c;if(n!=166&&n!=167)continue;
       int v=0;for(int x:{a,b,c})v+=(111-2*x)*(111-2*x);
       switch(v){
         case 11:case 43:case 51:case 75:case 115:case 171:case 179:case 203:
         case 243:case 267:case 275:case 331:case 371:case 395:case 403:case 435:
           reach[a][b][c]=0;q.push({a,b,c});
       }
    }
    while(!q.empty()){
        auto x=q.front();q.pop();
        int d=reach[x[0]][x[1]][x[2]]+1;if(d>5)continue;
        for(int i=0;i<3;i++)for(int s:{1,-1}){
           auto y=x;y[i]+=s;auto& v=reach[y[0]][y[1]][y[2]];
           if(v>d){v=d;q.push(y);}
        }
    }
}
struct Sweep{
    int zeros[K]{},slots[K][4]{},v[N]{};
    U total=0,nz[5]{},balanced=0,energy=0,found=0,dual=0,branches=0;
    Complex fc[6][166];
    D profit[N];
    bool root[N]{};
    int spin[N],loc[N],flips[6],freq[166],num;
    D partial[N+1];
    D project(){
       fill(profit,profit+N,0);
       D total=0;
       for(int i=0;i<166;++i){
          auto p=fc[0][i];D x=p.x,y=p.y;
          if(p.norm()<=bound[0])continue;
          int scale=min(120,int((p.norm()-bound[0])/2500000000000LL)+1);
          int a=int(3*x*scale/135000000LL),b=int(y*scale/135000000LL);
          D rad=(D(a)*a+3*D(b)*b)*N1*N1;
          if(rad<=0)continue;
          D h=D(sqrt(double(rad)));
          while(h*h<rad)++h;
          D g=x*a+y*b-h;
          if(g<=0)continue;
          total+=g;
          auto d=delta[i];
          for(int j=0;j<N;++j)profit[j]-=a*d[j].x+b*d[j].y;
       }
       num=0;
       for(int i=0;i<N;i++)if(!root[i]){
          profit[i]*=spin[i];loc[num++]=i;
       }
       auto by=[&](int a,int b){return profit[a]>profit[b];};
       // Maintain an ordered prefix only when the cheap test does not decide.
       D maxscore[5]={};
       for(int i=0;i<num;i++){
          D z=profit[loc[i]];
          for(int j=4;j>=0&&z>maxscore[j];--j){
              if(j<4)maxscore[j+1]=maxscore[j];
              maxscore[j]=z;
          }
       }
       D best=0;for(auto t:maxscore)best+=t;
       if(best<total)return -1;
       sort(loc,loc+num,by);
       partial[0]=0;
       for(int i=0;i<num;i++)partial[i+1]=partial[i]+max(D(0),profit[loc[i]]);
       return total;
    }
    void show(int d){
       ++found;cout<<"hit "<<d<<" ";
       for(int i=0;i<N;++i){
          int a=spin[i];for(int j=0;j<d;++j)if(flips[j]==i)a=-a;
          cout<<(a>0?'+':'-');
       }
       cout<<endl;
    }
    void dfs(int lo,int d,D rem,array<int,3> h){
       for(int j=lo;j<num;++j){
          int i=loc[j],s=spin[i];
          if(profit[i]+partial[min(j+6-d,num)]-partial[j+1]<rem)break;
          auto b=h;b[i%3]+=s;
          if(reach[b[0]][b[1]][b[2]]>5-d)continue;
          ++branches;
          bool more=true,ok=true;
          for(int f:freq){
             auto a=fc[d-1][f],u=delta[f][i];
             a.x+=s*u.x;a.y+=s*u.y;
             if(a.norm()>bound[5-d]){more=false;break;}
             ok&=a.norm()<=bound[0];fc[d][f]=a;
          }
          if(!more)continue;
          flips[d-1]=i;
          if(ok&&!reach[b[0]][b[1]][b[2]])show(d);
          if(d<5)dfs(j+1,d+1,rem-profit[i],b);
       }
    }
    void attempt(int* bit,array<int,3> h){
       ++balanced;auto p=fc[0];
       for(int k=0;k<42;k++){
          Group t{};
          for(int i=0;i<blocks;i++){
             auto& z=prec[k][i][bit[i]];
             for(int a=0;a<4;++a)t.x[a]+=z.x[a],t.y[a]+=z.y[a];
          }
          for(int a=0;a<4&&4*k+a<166;++a){
             auto& x=p[4*k+a];x={t.x[a],t.y[a]};
             if(x.norm()>bound[5])return;
          }
       }
       ++energy;
       for(int i=0;i<N;++i)spin[i]=1-2*(bit[i/7]>>(i%7)&1);
       D u=project();
       if(u<0)return;
       ++dual;
       for(int k=0;k<166;++k)freq[k]=k;
       partial_sort(freq,freq+12,freq+166,[&](int x,int y){return p[x].norm()>p[y].norm();});
       dfs(0,1,u,h);
    }
    void examine(Label l,int r,int a,int b,int d){
        if(!keep[l.t][l.d][r])return;
        int z=zeros[r];total++;nz[z]++;
        // The three arguments count twice the negative sites. Exclude zeros.
        if(a+b+d>344||a+b+d+2*z<322)return;
        array<int,3> orig={a/2,b/2,d/2};
        bool made=false;int bit[blocks]{};
        for(int q=0;q<(1<<z);q++){
            auto h=orig;
            for(int i=0;i<z;i++)if(q>>i&1)++h[slots[r][i]%3];
            if(reach[h[0]][h[1]][h[2]]>5)continue;
            if(!made){
               auto t=sign2[r];
               for(int i=0;i<N;++i)bit[i/7]|=int(t[v[i]]<0)<<(i%7);
               for(int i=0;i<z;++i)root[slots[r][i]]=true;
               made=true;
            }
            for(int i=0;i<z;i++){
                int j=slots[r][i];
                bit[j/7]=(bit[j/7]&~(1<<(j%7)))|((q>>i&1)<<(j%7));
            }
            attempt(bit,h);
        }
        for(int j=0;j<z;j++)root[slots[r][j]]=false;
    }
    void process(Label p){
        for(int i=N;i--;){
            int u=add[p1[p.x][i]][p2[p.y][i]];
            int t=v[i]=add[u][linear[p.t][i]];
            int z=op[t];test(zeros[z]<4);slots[z][zeros[z]++]=i;
        }
        for(int k=0;k<121;++k){
            Count h[3]{};
            for(int i=0;i<N;++i){
                auto a=values[k][v[i]];
                h[i%3].one+=a.one;h[i%3].two+=a.two;
            }
            for(int i=0;i<6;i++)examine(p,k+121*i,(h[0].one>>(8*i))&255,(h[1].one>>(8*i))&255,(h[2].one>>(8*i))&255);
            for(int i=0;i<5;i++)examine(p,k+121*(i+6),(h[0].two>>(8*i))&255,(h[1].two>>(8*i))&255,(h[2].two>>(8*i))&255);
        }
        for(int i:v)zeros[op[i]]=0;
    }
};
int main(int argc,char**){
    tables();
    if(argc==2){
       string s;
       while(cin>>s){
          test(s.size()==333);int u[blocks]{};array<int,3> h{};
          for(int i=0;i<N;i++)if(s[i]=='-'){u[i/7]|=1<<(i%7);h[i%3]++;}
          Sweep a;a.attempt(u,h);cout<<"planted "<<a.found<<endl;
       }
       return 0;
    }
    field();auto labels=orbit();cout<<"catalogue "<<labels.size()<<endl;
    int l,r;while(cin>>l>>r){
        test(0<=l&&l<r&&r<=int(labels.size()));
        auto start=clock();Sweep a;
        for(int i=l;i<r;++i)a.process(labels[i]);
        cout<<"range "<<l<<" "<<r<<" "<<a.total;
        for(auto v:a.nz)cout<<" "<<v;
        cout<<" "<<a.balanced<<" "<<a.energy<<" "<<a.found<<" "<<a.dual<<" "<<a.branches<<endl;
        cerr<<"cpu "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
}
