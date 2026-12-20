// Independent ternary test at the primitive conductor. The 37-axis
// projectors are applied as ordinary circulant integer matrices.
// In the phase search, a signed singleton at an ordinary index i
// gives the same primitive character as its three-letter block.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using Key=array<int,12>;
using Triple=array<Key,3>;
static void assure(bool q,int n){if(!q){cerr<<"failed ternary test "<<n<<"\n";exit(2);}}
#define check(x) assure((x),__LINE__)
static int mod(int n){return (n%3+3)%3;}
static int wt(U t){return __builtin_popcountll(t);}
static int low(U t){return __builtin_ctzll(t);}
static int orb[37],rep[12],chi[37],ix[111],at0[111],mirror[37];
static vector<int> reps;
static int cubic[37];
static void init(){
    fill(chi+1,chi+37,-1);
    for(int j=1;j<37;j++)chi[j*j%37]=1;
    int c=0;
    fill(orb,orb+37,-1);
    for(int i=1;i<=36;i++)if(orb[i]<0){
        rep[c]=i;
        for(int v:{1,10,26})orb[i*v%37]=c;
        c++;
    }
    check(c==12);
    for(int i=0,k=1;i<36;i++,k=k*2%37)cubic[k]=i%3;
    for(int j=0;j<37;j++){
       mirror[j]=(37-j)%37;
    }
    for(int i=0;i<111;i++){
       ix[i]=(i%37?12*(i%3)+orb[i%37]:36+i%3);
       int j=i;while(j%9>=3)j+=111;
       at0[i]=j;
    }
    bool vis[111]{};
    for(int s=1;s<111;s++)if(!vis[s]&&s%3!=2){
       reps.push_back(s);
       for(int t:{1,10,100})vis[t*s%111]=vis[111-t*s%111]=true;
    }
    check(reps.size()==19);
}
// Arithmetic in a 6-dimensional summand. Vectors are stored at one
// representative per noncentral orbit, with implicit zero at index 0.
static constexpr int N=729;
struct Field{
    int plus;
    Key points[N];
    int inverse[N],base[12],one;
    int times[N][N],add[N][N],op[N],star[N];

    int label(Key a)const{
        int n=0;
        for(int i=5;i>=0;i--)n=3*n+mod(a[base[i]]);
        return n;
    }
    void setup(int sign){
       plus=sign;
       // Generate the image of the quadratic idempotent by its columns.
       vector<Key> span;
       for(int i=0;i<12;i++){
           Key z{};
           for(int j=1;j<37;j++)if(orb[j]==i)for(int k=0;k<12;k++){
              int d=(37+rep[k]-j)%37;
              z[k]=mod(z[k]+2*((d==0)-1+sign*chi[d]));
           }
           for(int n=0;n<int(span.size());n++){
              int u=z[base[n]];
              for(int j=0;j<12;j++)z[j]=mod(z[j]-u*span[n][j]);
           }
           int k=0;while(k<12&&z[k]==0)k++;
           if(k==12)continue;
           base[span.size()]=k;
           if(z[k]==2)for(int& a:z)a=mod(-a);
           span.push_back(z);
       }
       check(span.size()==6);
       fill_n(inverse,N,-1);
       Key e{};
       for(int j=0;j<12;j++)e[j]=mod(2*(sign*chi[rep[j]]-1));
       one=label(e);
       for(int n=0;n<N;n++){
          Key z{};
          for(int k=0,q=n;k<6;k++,q/=3)for(int j=0;j<12;j++)
             z[j]=mod(z[j]+(q%3)*span[k][j]);
          int l=label(z);
          check(inverse[l]<0);inverse[l]=n;points[l]=z;
       }
       check(e==points[one]);
       for(int n=0;n<N;n++){
          Key z{};for(int i=0;i<12;i++)z[i]=points[n][orb[mirror[rep[i]]]];
          star[n]=label(z);
          for(int i=0;i<12;i++)z[i]=-points[n][i];
          op[n]=label(z);
          for(int m=0;m<N;m++){
             int q=0;
             for(int j=5;j>=0;j--){
                int h=base[j];q=q*3+mod(points[n][h]+points[m][h]);
             }
             add[n][m]=q;
          }
       }
       // Products of basis elements by direct cyclic convolution.
       int basis[6][N];
       for(int k=0,t=1;k<6;k++,t*=3)for(int m=0;m<N;m++){
          Key a{};
          for(int i=0;i<12;i++)for(int j=1;j<37;j++)if(j!=rep[i]){
             a[i]+=points[t][orb[j]]*points[m][orb[(rep[i]+37-j)%37]];
          }
          for(int& v:a)v=mod(v);
          basis[k][m]=label(a);check(points[basis[k][m]]==a);
       }
       for(int m=0;m<N;m++){
           times[0][m]=0;
           for(int i=0,d=1;i<6;i++,d*=3)for(int k=d;k<3*d;k++)
               times[k][m]=add[times[k-d][m]][basis[i][m]];
           check(times[one][m]==m);
       }
    }
    // Solve the three product equations in the field itself.
    vector<Triple> solve(int total,int w){
       vector<Triple> out;
       int val[]={0,one,op[one]};
       int R=val[total],target=val[mod(-w)],diag=val[mod(total-w)];
       for(int a=0;a<N;a++)if(times[a][star[a]]==R){
          for(int d=0;d<N;d++)if(times[a][star[d]]==times[d][star[a]]){
             int k=add[add[op[R]][times[d][star[d]]]][target];
             if(!a&&k)continue;
             for(int p=0;p<N;p++)if(add[times[p][star[a]]][times[a][star[p]]]==k){
                if(!a&&times[p][star[d]]!=times[d][star[p]])continue;
                int b=add[add[p][op[a]]][op[d]],c=add[add[p][op[a]]][d];
                check(add[add[times[b][star[p]]][times[c][star[b]]]][times[p][star[c]]]==target);
                check(add[add[times[p][star[p]]][times[b][star[b]]]][times[c][star[c]]]==diag);
                out.push_back({points[p],points[b],points[c]});
             }
          }
       }
       check(out.size()==(total?20412:w?756:729));
       return out;
    }
};
static Field pos,neg;
struct Bits{
   U a=0,b=0;
   U mask()const{return a|b;}
   Bits flip()const{return {b,a};}
   Bits operator+(Bits z)const{
      U f=a^z.a,g=b^z.b;
      return {(f&~g)|(b&z.b),(g&~f)|(a&z.a)};
   }
   Bits by(Bits z)const{return {(a&z.a)|(b&z.b),(a&z.b)|(b&z.a)};}
   int get(int i)const{return int((a>>i)&1)+2*int((b>>i)&1);}
   void set(int i,int v){if(mod(v)==1)a|=U(1)<<i;if(mod(v)==2)b|=U(1)<<i;}
   int count(U m)const{return wt(a&m)-wt(b&m);}
};
static Bits pack(const Triple& v){
   Bits b;
   for(int t=0;t<3;t++)for(int i=0;i<12;i++)b.set(12*t+i,v[t][i]);
   return b;
}
static Triple perm(const Triple& x,int j){
    Triple out{};
    for(int t=0;t<3;t++)for(int k=0;k<12;k++)out[t][k]=x[t][orb[j*rep[k]%37]];
    return out;
}
static int dot(Bits a,Bits b){
   return wt(a.a&b.a)+wt(a.b&b.b)-wt(a.a&b.b)-wt(a.b&b.a);
}
struct System{
   Bits row[36];
   U piv=0;
   bool ok=true;
   static constexpr U variables=(1ull<<36)-1;
   void put(Bits r){
       while(U w=r.mask()&variables){
           int i=low(w);
           if(r.get(i)==2)r=r.flip();
           if(!(piv>>i&1)){piv|=1ull<<i;row[i]=r;return;}
           r=r+row[i].flip();
       }
       if(r.mask())ok=false;
   }
};
// For a shift s, index by the orbit of an endpoint in a
// difference. Sum the coefficients of all differences incident
// to that endpoint. Precompute the action on groups of six values.
static Bits lin[19][7][729],carry[19][7][729];
static int back[4096];
static void setup(){
    init();pos.setup(1);neg.setup(-1);
    fill(back,back+4096,-1);
    for(int n=0;n<729;n++){
       Bits q;
       for(int i=0,v=n;i<6;i++,v/=3)q.set(i,v);
       back[q.a+64*q.b]=n;
    }
    for(int k=0;k<19;k++){
        int s=reps[k],c[39][42]{},d[39][42]{};
        for(int i=0;i<111;i++){
           int j=(i+s)%111,h=ix[i],l=ix[j];
           ++c[l][h];--c[h][l];
           int v=(at0[j]+333-at0[i])%333;
           check(v%111==s);
           int corr=mod(-v/111-s/3);
           if(corr){
               check(corr==1&&i%3==2&&j%3==0);
               d[h][l]++;
           }
        }
        for(int b=0;b<7;b++)for(int n=0;n<729;n++){
            Bits a,v;
            for(int i=0;i<39;i++){
                int x=0,y=0;
                for(int j=0,q=n;j<6;j++,q/=3){
                    x+=q%3*c[i][6*b+j];y+=q%3*d[i][6*b+j];
                }
                a.set(i,x);v.set(i,y);
            }
            lin[k][b][n]=a;carry[k][b][n]=v;
        }
    }
}
using E=array<int,2>;
static E rot(E a,int k){
    for(k=mod(k);k;k--)a={-a[1],a[0]-a[1]};
    return a;
}
static int mag(E a){return a[0]*a[0]+a[1]*a[1]-a[0]*a[1];}
static int sgn(int a){return mod(a)==2?-1:mod(a);}
struct Job{
    int id,M,L,h,t,m,w,r,weight;
    E total[3],center[3];
    Bits fixedpart,central,marks;
    int goal[3][3],want[19],alpha[3]{};
    vector<array<E,19>> aims;
    I cnt[9]{};
    bool read(){
       E W;int g;
       if(!(cin>>id>>M>>L>>h>>t>>W[0]>>W[1]>>g))return false;
       w=mod(W[0]+W[1]);r=mod(t+w);
       int z=0;m=M;
       for(auto& a:total){check(bool(cin>>a[0]>>a[1]));z+=mag(a);}
       check(z==L&&37*M==36*t+L);
       for(int i=0;i<3;i++){
           E& a=center[i];check(bool(cin>>a[0]>>a[1]));
           int f=sgn(a[0]+a[1]);m-=mag(a);
           while(alpha[i]<3&&rot(E{f,0},alpha[i])!=a)alpha[i]++;
           check(alpha[i]<3);
           fixedpart.set(36+i,f*alpha[i]);
           central.set(36+i,f);
           for(int j=0;j<12;j++)central.set(12*i+j,f);
       }
       check(m>=0&&m%3==0);m/=3;
       int n;check(bool(cin>>n)&&n>0);
       for(int j=0;j<n;j++){
           E u;int b;
           check(bool(cin>>u[0]>>u[1]>>b)&&abs(b)==1&&mod(u[0]+u[1])==w);
           array<E,19> v;
           if(!j)check(u==W&&g==b);
           for(int l=0;l<19;l++){
               int s=reps[l],d=s%37;
               E y=s%3?E{h,0}:E{M-t,0};
               if(d&&s%3){
                   E a=rot(u,b*cubic[d]);
                   y[0]+=a[0];y[1]+=a[1];
               }
               if(!j)want[l]=mod(y[1]);
               check(want[l]==mod(y[1]));
               // Remove the factor from the quotient representative
               // s in the triple of ordinary difference counts.
               v[l]=rot(y,-s/3);
           }
           aims.push_back(v);
       }
       return true;
    }
    bool costs(){
       for(int t=0;t<3;t++){
           U z=4095ull<<(12*t);
           int d=marks.count(z);
           int x=(total[t][0]-center[t][0])/3,y=(total[t][1]-center[t][1])/3;
           check(x*3+center[t][0]==total[t][0]&&y*3+center[t][1]==total[t][1]);
           if((d-x-y)%3)return false;
           int c=(d-x-y)/3;
           if(abs(c)+abs(x+c)+abs(y+c)>wt(z&marks.mask()))return false;
           goal[t][0]=x+c;goal[t][1]=y+c;goal[t][2]=c;
       }
       return true;
    }
    void form(System& eq){
       int a[7];
       for(int b=0;b<7;b++)a[b]=back[(marks.a>>(6*b)&63)+64*(marks.b>>(6*b)&63)];
       for(int k=0;k<19;k++){
          Bits row;
          for(int b=0;b<7;b++)row=row+lin[k][b][a[b]];
          int u=want[k]-dot(row,fixedpart);
          if(reps[k]%3){
             Bits extra=carry[k][0][a[0]]+carry[k][1][a[1]]+carry[k][6][a[6]];
             u+=dot(extra,marks);
          }
          row=row.by(marks);row.a&=System::variables;row.b&=System::variables;
          row.set(36,u);eq.put(row);
       }
       for(int j=0;j<3;j++){
          U b=4095ull<<(12*j);
          Bits row{marks.a&b,marks.b&b};
          row.set(36,goal[j][1]-goal[j][2]);eq.put(row);
       }
    }
    Bits gen[36];
    void exact(Bits b){
        cnt[6]+=weight;
        for(int t=0;t<3;t++){
            U a=4095ull<<(12*t);
            if(marks.count(a&b.a)!=goal[t][1]||marks.count(a&b.b)!=goal[t][2])return;
        }
        cnt[7]+=weight;
        int at[111],z[111];
        for(int i=0;i<111;i++){
            int f=ix[i]<36?b.get(ix[i]):alpha[i%3];
            at[i]=(at0[i]+111*f)%333;
            z[i]=sgn(marks.get(ix[i]));
        }
        array<E,19> v;
        for(int k=0;k<19;k++){
           int s=reps[k],c[3]{};
           for(int i=0;i<111;i++){
               int j=(i+s)%111;
               c[(at[j]+333-at[i])%333/111]+=z[i]*z[j];
           }
           v[k]={c[0]-c[2],c[1]-c[2]};
           if(!k&&none_of(aims.begin(),aims.end(),[&](auto& a){return a[0]==v[0];}))return;
        }
        if(find(aims.begin(),aims.end(),v)==aims.end())return;
        cnt[8]+=weight;
        cout<<"hit "<<id<<" "<<marks.a<<" "<<marks.b<<" "<<b.a<<" "<<b.b<<endl;
    }
    void list(int k,Bits v){
        if(!k){exact(v);return;}
        list(k-1,v);list(k-1,v+gen[k-1]);list(k-1,v+gen[k-1].flip());
    }
    void finish(System& eq){
        int dim=m-wt(eq.piv);
        check(dim>=0);cnt[3]=max(cnt[3],I(dim));
        if(!eq.ok)return;
        cnt[4]+=weight;
        I u=weight;
        for(int j=0;j<dim;j++)u*=3;
        cnt[5]+=u;
        Bits affine[36],origin;
        for(int j=35;j>=0;j--)if(eq.piv>>j&1){
           Bits a=eq.row[j];a.a^=1ull<<j;
           U left=a.mask()&eq.piv;
           while(left){
              int i=low(left);
              Bits sub=affine[i];sub.a|=1ull<<i;
              a=a+(a.get(i)==1?sub.flip():sub);
              left&=left-1;
           }
           affine[j]=a;
           origin.set(j,a.get(36));
        }
        U f=marks.mask()&System::variables&~eq.piv;
        int n=0;
        for(;f;f&=f-1){
           int j=low(f);Bits b;
           b.set(j,1);
           for(U k=eq.piv;k;k&=k-1)b.set(low(k),-affine[low(k)].get(j));
           gen[n++]=b;
        }
        check(n==dim);
        list(dim,origin);
    }
    void run(){
        auto P=pos.solve(r,w),Q=neg.solve(r,w);
        sort(P.begin(),P.end());
        int n=int(P.size());
        vector<int> mate(n);
        vector<Bits> left(n),right(n);
        vector<bool> inserted(n);
        auto index=[&](Triple a){
            int i=lower_bound(P.begin(),P.end(),a)-P.begin();
            check(i<n&&a==P[i]);return i;
        };
        // A cube decimation swaps the two summands. Encode a
        // pair by (i,j) in the positive summand, where j is the
        // negative entry after decimation by 8.
        for(int i=0;i<n;i++){
           check(!i||P[i-1]!=P[i]);
           mate[i]=index(perm(P[i],64%37));
           left[i]=pack(P[i])+central;
           int j=index(perm(Q[i],8));
           check(!inserted[j]);inserted[j]=true;
           right[j]=pack(Q[i]);
        }
        I total=0;
        for(int i=0;i<n;i++){
           int k=mate[i];check(mate[k]==i&&inserted[i]);
           if(i>k)continue;
           for(int j=i;j<n;j++){
               int l=mate[j];if(i>l)continue;
               if(i==j&&j>k)continue;
               if(i==k&&j>l)continue;
               if(i==l&&j>i)continue;
               weight=i==j&&j==k?1:i==k&&j==l?2:4;
               total+=weight;
               marks=left[i]+right[j];
               if(wt(marks.mask()&System::variables)!=m)continue;
               cnt[0]+=weight;
               if(!costs())continue;
               cnt[1]+=weight;
               System eq;form(eq);finish(eq);cnt[2]+=weight;
           }
        }
        check(total==I(n)*n&&cnt[1]==cnt[2]&&cnt[5]==cnt[6]);
        cout<<"done "<<id<<" "<<m<<" "<<r<<" "<<w;
        for(auto x:cnt)cout<<" "<<x;
        cout<<endl;
    }
};
int main(){
    setup();
    for(;;){
        Job a{};
        if(!a.read())break;
        auto t=clock();a.run();
        cerr<<a.id<<" "<<(clock()-t)*1./CLOCKS_PER_SEC<<endl;
    }
    check(cin.eof());
}
