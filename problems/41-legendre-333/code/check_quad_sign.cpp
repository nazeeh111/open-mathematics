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
using Vec=array<int,37>;
using Sum=array<int,6>;
using W=array<int,111>;
using Row=array<int,333>;
using Key=array<int,12>;
using Triple=array<Key,3>;
static void check(bool q){if(!q){cerr<<"failed ternary test\n";exit(2);}}
static int mod(int n){return (n%3+3)%3;}
static int wt(U t){return __builtin_popcountll(t);}
static int low(U t){return __builtin_ctzll(t);}
static int orb[37],rep[12],chi[37],ix[111],at0[111],lift[111],mirror[37];
static vector<int> reps;
static Vec proj;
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
    for(int j=0;j<37;j++){
       proj[j]=mod(2*((j==0)-1+chi[j]));
       mirror[j]=(37-j)%37;
    }
    for(int i=0;i<111;i++){
       ix[i]=(i%37?12*(i%3)+orb[i%37]:36);
       int j=i;while(j%9>=3)j+=111;
       at0[i]=j;
       lift[i]=j/111;
    }
    bool vis[111]{};
    for(int s=1;s<111;s++)if(!vis[s]){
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
    vector<Triple> sols[3];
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
    const vector<Triple>& solve(int r){
       if(!sols[r].empty())return sols[r];
       if(!r){sols[r].push_back({});return sols[r];}
       int e=r==1?one:op[one];
       for(int a=0;a<N;a++)if(times[a][star[a]]==e){
          // Prescribe a=U0+U1+U2 and d=U1-U2, and recover U0=p.
          for(int d=0;d<N;d++)if(times[a][star[d]]==times[d][star[a]]){
             int k=add[op[e]][times[d][star[d]]];
             for(int p=0;p<N;p++)if(add[times[p][star[a]]][times[a][star[p]]]==k){
                int b=add[add[p][op[a]]][op[d]],c=add[add[p][op[a]]][d];
                check(add[add[times[b][star[p]]][times[c][star[b]]]][times[p][star[c]]]==0);
                check(add[add[times[p][star[p]]][times[b][star[b]]]][times[c][star[c]]]==e);
                sols[r].push_back({points[p],points[b],points[c]});
             }
          }
       }
       check(sols[r].size()==20412);return sols[r];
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
static bool first(const Triple& a){
    for(int j=2;j<=36;j++)if(chi[j]==1){
       Triple b{};
       for(int t=0;t<3;t++)for(int k=0;k<12;k++)b[t][k]=a[t][orb[j*rep[k]%37]];
       if(b<a)return false;
    }
    return true;
}
struct System{
   // An augmented row stores coefficients, a scalar RHS and up to
   // 18 extra RHS entries for the divided trace.
   Bits row[58];
   int n=0;U piv=0;
   static constexpr U variables=(1ull<<36)-1;
   bool put(Bits r){
       while(U w=r.mask()&variables){
           int i=low(w);
           if(r.get(i)==2)r=r.flip();
           if(!(piv>>i&1)){piv|=1ull<<i;row[i]=r;return true;}
           r=r+row[i].flip();
       }
       if(!(r.mask()>>36))return true;
       if(r.mask()>>37){check(n<22);row[36+n++]=r;return true;}
       return false;
   }
};
// For a half component normalized first, fix its orbit size. Only
// exceptional short orbits contribute to the correction from six
// times the normalized count to the full count.
static int period(const Triple& x){
    int l=0;
    for(int j=1;j<=36;j++)if(chi[j]==1){
       Triple y{};
       for(int t=0;t<3;t++)for(int k=0;k<12;k++)y[t][k]=x[t][orb[j*rep[k]%37]];
       l+=y==x;
    }
    check(l>0&&18%l==0);return 18/l;
}
static int mode=0;
struct Job{
   I weight=1;
   int id,M,mean,tr,b,h;
   Sum totals,center;
   bool split;
   I basecount=0,retained=0,systems=0,solves=0,assign=0,recover=0,full=0;
   W w;
   Bits marks,gen[36];int dim;
   int goal[3][3];
   int target[111][3];
   vector<Bits> aux;
   bool read(){
      if(!(cin>>id>>M>>mean>>tr>>b>>h))return false;
      for(int& a:totals)check(bool(cin>>a));
      center=h?Sum{0,0,-1,0,-1,0}:Sum{1,0,0,0,0,0};
      split=(tr*tr-37*b*b)%3==0;
      if(split&&(tr+b)%3)b=-b;
      check(!split||(tr+b)%6==0);
      return true;
   }
   bool costs(Bits shape){
      for(int t=0;t<3;t++){
         U m=4095ull<<(12*t);
         int mass=shape.count(m);
         int x=(totals[t*2]-center[t*2])/3,y=(totals[t*2+1]-center[t*2+1])/3;
         check(x*3+center[t*2]==totals[t*2]&&y*3+center[t*2+1]==totals[t*2+1]);
         if((mass-x-y)%3)return false;
         int c=(mass-x-y)/3;
         if(abs(c)+abs(x+c)+abs(y+c)>wt(m&shape.mask()))return false;
         goal[t][0]=x+c;goal[t][1]=y+c;goal[t][2]=c;
      }
      return true;
   }
   bool form(System& eq){
       for(int i=0;i<111;i++){
           if(ix[i]==36)w[i]=center[2*(i%3)];
           else{int z=marks.get(ix[i]);w[i]=z==2?-1:z;}
       }
       for(int s:reps){
           int c=0,moment=0,l[36]{};
           for(int i=0;i<111;i++){
               int j=(i+s)%111,p=w[i]*w[j];
               c+=p;
               if(!p)continue;
               int v=(at0[j]+333-at0[i])%333;
               check(v%111==s);
               moment+=p*(v/111);
               if(ix[j]<36)l[ix[j]]+=p;
               if(ix[i]<36)l[ix[i]]-=p;
           }
           int special=mod(-s/3-(s%3==2));
           int value=(s%3?h:M+(chi[s%37]*b-tr)/2);
           check((c-value)%3==0);
           for(int i=0;i<3;i++)target[s][i]=(c-value)/3+(i==special?value:0);
           Bits r;
           for(int i=0;i<36;i++)r.set(i,l[i]);
           r.set(36,special*value-moment);if(!eq.put(r))return false;
       }
       for(int t=0;t<3;t++){
           Bits z;
           for(int i=0;i<12;i++)z.set(t*12+i,marks.get(t*12+i));
           z.set(36,goal[t][1]+2*goal[t][2]);
           if(!eq.put(z))return false;
       }
       if(split){
          // On each half projection it suffices to check
          // six independent entries as right hand sides.
          for(int t=0;t<3;t++)for(int j=0;j<6;j++){
             int site=rep[pos.base[j]];Bits a;
             for(int i=0;i<12;i++){
                int z=0;for(int m:{1,10,26})z+=proj[(site+37-m*rep[i]%37)%37];
                a.set(12*t+i,z*marks.get(12*t+i));
             }
             a.set(37+6*t+j,1);
             if(!eq.put(a))return false;
          }
       }
       return true;
   }
   void emit(Bits v){
       assign+=weight;
       for(int t=0;t<3;t++){
           U m=4095ull<<(12*t);
           if(marks.count(m&v.a)!=goal[t][1]||marks.count(m&v.b)!=goal[t][2])return;
       }
       recover+=weight;
       int where[111];
       for(int i=0;i<111;i++)where[i]=(at0[i]+111*(ix[i]==36?0:v.get(ix[i])))%333;
       for(int s:reps){
           int a[3]{};
           for(int i=0;i<111;i++){
               int j=(i+s)%111;
               int k=(where[j]+333-where[i])%333;
               a[k/111]+=w[i]*w[j];
           }
           for(int j=0;j<3;j++)if(a[j]!=target[s][j])return;
       }
       full+=weight;cout<<"hit "<<id<<" "<<marks.a<<" "<<marks.b<<" "<<v.a<<" "<<v.b<<endl;
   }
   void list(int k,Bits v){
       if(!k){emit(v);return;}
       list(k-1,v);list(k-1,v+gen[k-1]);list(k-1,v+gen[k-1].flip());
   }
   static int eval(Bits a,Bits b){
       return mod(wt(a.a&b.a)+wt(a.b&b.b)-wt(a.a&b.b)-wt(a.b&b.a));
   }
   void finish(System& eq){
       systems+=weight;
       Bits affine[36];
       for(int j=35;j>=0;j--)if(eq.piv>>j&1){
           Bits r=eq.row[j];r.a^=1ull<<j;
           U left=r.mask()&eq.piv;
           while(left){
              int i=low(left);
              Bits sub=affine[i];sub.a|=1ull<<i;
              r=r+(r.get(i)==1?sub.flip():sub);
              left&=left-1;
           }
           affine[j]=r;
       }
       U f=marks.mask()&~eq.piv;
       dim=0;
       for(;f;f&=f-1){
           int j=low(f);Bits b;
           b.set(j,1);
           for(U k=eq.piv;k;k&=k-1)b.set(low(k),-affine[low(k)].get(j));
           gen[dim++]=b;
       }
       for(auto& a:aux){
          bool ok=true;
          for(int k=0;k<eq.n;k++)if(eval(a,eq.row[36+k])){ok=false;break;}
          if(!ok)continue;
          solves+=weight;
          Bits v;
          for(U k=eq.piv;k;k&=k-1)v.set(low(k),eval(a,affine[low(k)]));
          list(dim,v);
       }
   }
   void run(){
       int r=mod((tr+b)/2),s=mod((tr-b)/2);
       auto& x=pos.solve(r);auto& y=neg.solve(s);
       check(s);
       if(split){
          for(auto& e:pos.solve(mod((tr+b)/6))){
             Bits a;a.set(36,1);
             for(int t=0;t<3;t++)for(int k=0;k<6;k++)a.set(37+6*t+k,e[t][pos.base[k]]);
             aux.push_back(a);
          }
       }else{Bits a;a.set(36,1);aux.push_back(a);}
       Bits c;
       for(int j=0;j<36;j++)c.set(j,center[2*(j/12)]);
       vector<Bits> other;
       for(auto& d:(mode==1?x:y))other.push_back(c+pack(d));
       for(auto& a:(mode==1?y:x))if(first(a)){
           weight=mode?6-period(a):1;
           if(!weight)continue;
           Bits z=pack(a);
           for(auto& t:other){
              Bits shape=z+t;
              if(3*wt(shape.mask())+(h?2:1)!=M)continue;
              basecount+=weight;
              if(!costs(shape))continue;
              retained+=weight;marks=shape;
              System eq;if(form(eq))finish(eq);
           }
       }
       cout<<"done "<<id<<" "<<basecount<<" "<<retained<<" "<<systems<<" "<<solves
           <<" "<<assign<<" "<<recover<<" "<<full<<endl;
   }
};
int main(int argc,char** argv){
   if(argc>1)mode=atoi(argv[1]);
   check(0<=mode&&mode<=2);
   init();pos.setup(1);neg.setup(-1);
   for(;;){Job j;if(!j.read())break;j.run();}
}
