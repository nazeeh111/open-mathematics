// One reflected H3 sign row. Count necessary first words.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>
#include <map>
using namespace std;
using U=uint64_t;
using A=array<int,3>;
using X=array<int,5>;
using Word=array<int,18>;
struct Digits {int m; A t; array<int,12> mixed;};
static vector<Digits> trial[6];
struct Shape {int s; int x0,x1,x2,weight,base;};
static map<int,vector<Shape>> shapes;
static int cs[333],S,Vs[7][12],a0;
static Word w;
static int h3[18][12];
static int power(int k){int q=1;while(k-->0)q=q*2%37;return q;}
static void need(bool a){if(!a)exit(2);}
static void init(){
   int n;need(bool(cin>>n)&&n==25846028);for(int& a:cs)need(bool(cin>>a));
   need(bool(cin>>n));
   for(int j=0;j<n;j++){
      X x;for(auto& a:x)cin>>a;
      int s=x[0]+2*x[3];int c[5]={1},y[5]={};
      for(int k=1;k<5;k++)c[k]=(x[k]-1)%6==0?1:-1;
      int mask=0;
      for(int i=1;i<5;i++)if(c[i]<0)mask|=1<<(i-1);
      y[0]=(37-x[0])/12;
      for(int i=1;i<5;i++)y[i]=(36+c[i]-x[i])/6;
      shapes[s].push_back({s,y[0],y[1],y[4],mask,j});
   }
   for(int i=0;i<6;i++)for(int t=0;t<3;t++)for(int q=0;q<12;q++){
      int u=0;
      for(int b:{1,10,26})u+=cs[(111*t+9*(power(i+q)*b%37))%333];
      h3[3*i+t][q]=-4*u;
   }
}
static U tot[32];
static int cnt[13][13][13][13],one[7][7][7];
static void counts(){
   // signed-choice distributions, adjusted for the base of negative signs
   for(int a=0;a<=12;a++)for(int b=0;a+b<=12;b++){
      int v[13][13]={};v[0][0]=1;
      int o[7]={1};
      for(int k=0;k<a+b;k++){
         for(int i=12;i>=0;i--)for(int j=12;j>=0;j--){
            int s=v[i][j];v[i][j]=0;
            if(!s)continue;
            int h=k<a;
            v[i+h][j+h]+=s;v[i+1-h][j+h]+=s;v[i+h][j+1-h]+=s;
         }
      }
      for(int i=0;i<13;i++)for(int j=0;j<13;j++)cnt[a][b][i][j]=v[i][j];
      if(a+b>6)continue;
      for(int k=0;k<a+b;k++)for(int i=6;i>=0;i--)o[i]=(k<a?2:1)*(i?o[i-1]:0)+(k<a?1:2)*o[i];
      for(int j=0;j<=6;j++)one[a][b][j]=o[j];
   }
}
// Multiplication by 2^6 acts as inversion modulo H3.
// t=0 is stored at j=2^i, 0<=i<6. The moving triples are
// stored at t=1 with 0<=i<12, so j and -j both occur.
using Mix=array<int,36>;
using Zero=array<int,12>;
static constexpr int scale=1000000,cut=25846028;
static Mix center[16],motion[12][3];
static Zero fixedpart[6][3];
static void make_table(){
   for(int q=0;q<12;q++)for(int d=0;d<3;d++){
       int k=1+3*d,t=3*q+d;
       for(int mask=0;mask<16;mask++){
           int x=cs[0];
           for(int i=1;i<5;i++)x+=(mask>>(i-1)&1?-2:2)*cs[37*k*i%333];
           center[mask][t]=x;
       }
       for(int j=0;j<12;j++)for(int i=0;i<3;i++){
           int y=0,h=0;
           for(int b:{1,10,26}){
               int w=9*(power(q+j)*b%37);
               y-=4*cs[(37*k*(1+3*i)+w)%333];
               h-=4*cs[(111*k*i+w)%333];
           }
           motion[j][i][t]=y;
           if(j<6){
               if(!d)fixedpart[j][i][q]=h;
               else need(fixedpart[j][i][q]==h);
           }
       }
   }
}
struct ASet{
    int n=0,labels[729];
    Zero a[729];
    U pref[12][152][12];
    void add(int h,Zero z){
        labels[n]=h;a[n++]=z;
    }
    int words=0;
    void tables(){
        words=(n+63)/64;
        for(int j=0;j<12;j++){
            for(int t=0;t<=151;t++)for(int h=0;h<words;h++)pref[j][t][h]=0;
            for(int i=0;i<n;i++){
                int t=(a[i][j]+75*scale)/scale;
                need(t>=0&&t<151);
                pref[j][t+1][i>>6]|=U(1)<<(i&63);
            }
            for(int t=1;t<=151;t++)for(int h=0;h<words;h++)pref[j][t][h]|=pref[j][t-1][h];
        }
    }
};
static ASet sets[7];
static int use[7];
static vector<Shape> goal[13][13];
static U full,tried,coarse,fine,kept,queries;
static string key;
static void emit(int slot,int j,int k){
   cout<<"hit "<<key<<" "<<slot<<" ";
   for(int a:w)cout<<(a+3)/2;
   cout<<" "<<j<<" "<<k<<"\n";
}
static inline void test(int code,const Mix& z,const Shape& v){
    const ASet& p=sets[v.x0];
    if(!p.n)return;
    tried+=p.n;++queries;
    const Mix& b=center[v.weight];
    U mask[12];
    int m=p.words;
    for(int j=0;j<m;j++)mask[j]=~U(0);
    for(int h=0;h<12;h++){
        int f=3*h;
        int x=z[f]+b[f],y=z[f+1]+b[f+1],q=z[f+2]+b[f+2];
        int l=-cut-min(x,min(y,q)),r=cut-max(x,max(y,q));
        if(l>r||l>72*scale||r<-72*scale)return;
        int i=(max(-72*scale,l)+75*scale)/scale;
        int a=(min(72*scale,r)+75*scale)/scale+1;
        U orsum=0;
        for(int j=0;j<m;j++){
           mask[j]&=p.pref[h][a][j]^p.pref[h][i][j];
           orsum|=mask[j];
        }
        if(!orsum)return;
    }
    for(int j=0;j<m;j++)for(U t=mask[j];t;t&=t-1){
        ++coarse;
        int idx=64*j+__builtin_ctzll(t);need(idx<p.n);
        auto& a=p.a[idx];
        bool ok=true;
        for(int k=0;k<36;k++)if(abs(a[k/3]+b[k]+z[k])>cut){ok=false;break;}
        if(ok){++fine;emit(v.base,p.labels[idx],code);}
    }
}
static void middle(int j,int n,int code,const Zero& a){
    if(j==6){
        if(use[n])sets[n].add(code,a);
        return;
    }
    int q=w[3*j];
    if(abs(q)==3){middle(j+1,n+(q<0),code,a);return;}
    for(int i=0;i<3;i++){
        Zero y;
        for(int k=0;k<12;k++)y[k]=a[k]+q*fixedpart[j][i][k];
        middle(j+1,n+((q>0)==(i==0)),code|(i<<(2*j)),y);
    }
}
struct Node{int i,x;Mix z[3];};
static Node plan[13];
static void moving(int j,int u,int v,int code,const Mix& x){
    if(j==0){
        for(auto& h:goal[u][v])test(code,x,h);
        return;
    }
    auto& t=plan[j];
    for(int b=0;b<3;b++){
        Mix sum;
        for(int k=0;k<36;k++)sum[k]=x[k]+t.z[b][k];
        moving(j-1,u+((t.x>0)==(b==0)),v+((t.x>0)==(b==1)),code|(b<<(2*t.i)),sum);
    }
}
static void accept(int){
    ++tot[1];
    int a=0,b=0,d=0,h=0,j=0,m=0;
    bool flip=false,tie=true;
    for(int i=0;i<6;i++)if(w[3*i+1]!=w[3*i+2]){
       tie=false;flip=w[3*i+1]>w[3*i+2];break;
    }
    for(int i=0;i<18;i++){
       int u=w[i];
       if(i%3==0){a+=u==-1;b+=u==1;d+=u==-3;}
       else{h+=u==-1;j+=u==1;m+=u==-3;}
    }
    U ok=0;
    for(auto v:shapes[S]){
       int l=v.x0-d,u=v.x1-m,q=v.x2-m;
       if(min({l,u,q})<0)continue;
       auto n=U(one[a][b][l])*cnt[h][j][u][q];
       tot[3]+=n;tot[v.base+6]+=n;
       ok+=n;
    }
    tot[2]+=ok>0;
    tot[4]+=1;
    if(flip||!ok)return;
    ++kept;full+=ok;
    if(tie)tot[5]+=ok;
    for(int i=0;i<7;i++){sets[i].n=0;use[i]=0;}
    for(auto& x:shapes[S]){
        use[x.x0]=1;
        goal[x.x1][x.x2].push_back(x);
    }
    middle(0,0,0,Zero{});
    for(int i=0;i<7;i++)if(sets[i].n)sets[i].tables();
    int n=0;
    for(int i=0;i<12;i++){
        int r=w[3*(i%6)+1+(i>=6)];
        if(abs(r)==3)continue;
        auto& arg=plan[++n];
        arg.i=i;arg.x=r;
        for(int b=0;b<3;b++)for(int k=0;k<36;k++)arg.z[b][k]=r*motion[i][b][k];
    }
    U old=tried;
    moving(n,m,m,0,Mix{});
    need(tried-old==ok);
    for(auto& x:shapes[S])goal[x.x1][x.x2].clear();
}
static void scan(int i,int r,int k){
    if(i==6){
        if(r||k>9)return;
        ++tot[0];
        for(auto u:Vs[6])if(abs(u)>25846028)return;
        accept(k);return;
    }
    for(auto& v:trial[i]){
        int t=r-v.t[0];
        if(abs(t)>3*(5-i)||k+v.m>9)continue;
        for(int u=0;u<3;u++)w[3*i+u]=v.t[u];
        for(int j=0;j<12;j++)Vs[i+1][j]=Vs[i][j]+v.mixed[j];
        scan(i+1,t,k+v.m);
    }
}
static void run(string s){
    key=s;full=tried=coarse=fine=kept=queries=0;
    fill(tot,tot+32,0);
    for(int i=0;i<6;i++){
        trial[i].clear();
        for(int a:{-3,-1,1,3})for(int b:{-3,-1,1,3}){
            int c=2*(s[i]-'0')-9-a-b;
            if(abs(c)>3)continue;
            Digits v{};v.t={a,b,c};v.m=(abs(a)==3)+(abs(b)==3)+(abs(c)==3);
            for(int u=0;u<3;u++)for(int j=0;j<12;j++)
                v.mixed[j]+=(3-v.t[u])/2*h3[3*i+u][j];
            trial[i].push_back(v);
        }
    }
    for(auto& e:shapes){
        S=e.first;
        a0=S==3?3:-1;
        int a1=(1-a0)/2;
        fill(Vs[0],Vs[0]+12,-2*((3-a0)/2*cs[0]+(3-a1)*cs[111]));
        need((S-a0)%6==0);
        scan(0,(S-a0)/6,0);
    }
    need(tried==full&&2*tried==tot[3]+tot[5]);
    cout<<"done "<<s<<" "<<tot[0]<<" "<<tot[1]<<" "<<tot[3]<<" "<<kept<<" "<<tried<<" "<<queries<<" "<<coarse<<" "<<fine<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();counts();make_table();
    string s;
    while(cin>>s)run(s);
}
