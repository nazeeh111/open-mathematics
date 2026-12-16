// Exploratory relaxed reflect-reflect iteration. The first (sign)
// projection is exact at fixed cardinality; the Fourier projection
// works on a discrete grid. Only an external integer test accepts a pair.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
static constexpr int S=1<<15, B=1000000;
static void check(bool ok){if(!ok){cerr<<"invalid RRR state\n";exit(2);}}
static U seed;
static U random64(){
   U z=(seed+=0x9e3779b97f4a7c15ULL);
   z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
   z=(z^(z>>27))*0x94d049bb133111ebULL;
   return z^(z>>31);
}
static I divnear(I a,I b){
    return a<0?-((-a+b/2)/b):(a+b/2)/b;
}
struct Z{int a,b;};
static int cs[333],sn[333];
static void table(){
   int cutoff;check(bool(cin>>cutoff)&&cutoff==25846028);
   for(int& a:cs)check(bool(cin>>a)&&abs(a)<=B);
   for(int i=1;i<333;i++){
       I r=I(B)*B-I(cs[i])*cs[i];
       int a=int(sqrt(double(r)));
       check(I(a)*a<=r&&I(a+1)*(a+1)>r);
       sn[i]=i<=166?a:-a;
   }
}
// Integer twiddle factors. The sums below are small enough for signed 64-bit.
template<int N>struct Kernel{
    static constexpr int L=(N-1)/2;
    Z w[L+1][L+1]{};
    Kernel(){
        for(int i=0;i<=L;i++)for(int j=0;j<=L;j++){
            int t=(i*j%N)*(333/N);
            w[i][j]={cs[t],sn[t]};
        }
    }
    void apply(const Z* x,Z* y,int gap,int dir)const{
        Z sum[L+1],diff[L+1];
        int a=x[0].a,b=x[0].b;
        for(int j=1;j<=L;j++){
            const Z p=x[j*gap],q=x[(N-j)*gap];
            sum[j]={p.a+q.a,p.b+q.b};diff[j]={p.a-q.a,p.b-q.b};
            a+=sum[j].a;b+=sum[j].b;
        }
        y[0]={a,b};
        for(int i=1;i<=L;i++){
            I r0=I(B)*x[0].a,r1=I(B)*x[0].b,t0=0,t1=0;
            for(int j=1;j<=L;j++){
               I c=w[i][j].a,d=w[i][j].b;
               r0+=c*sum[j].a;r1+=c*sum[j].b;
               t0+=d*diff[j].b;t1+=d*diff[j].a;
            }
            y[i*gap]={int(divnear(r0-dir*t0,B)),int(divnear(r1+dir*t1,B))};
            y[(N-i)*gap]={int(divnear(r0+dir*t0,B)),int(divnear(r1-dir*t1,B))};
        }
    }
};
struct Orbit{
   vector<int> at;
};
struct Score{
    int cost=0,failed=0,peak=0;
};
template<int R,int J>struct Attempt{
   static constexpr int n=R*J;
   Kernel<R> r;Kernel<J> j;
   int pi[n]{},paired[n]{},unit,mode,step,m=1;
   Z x[n]{},b[n]{},v[n]{},q[n]{},best[n]{};
   int standard[2][n]{};
   vector<Orbit> orb;
   struct Bin{int sites=0,want[2]{};vector<pair<int,int>> small,large;};
   vector<Bin> bins;
   Attempt(int u,int opt,int beta):unit(u),mode(opt),step(beta){
      check(gcd(u,n)==1&&opt>=0&&opt<=2&&beta>=1&&beta<=180);
      check(opt==0||u==1||(opt==1&&u%R==1%R));
      bins.resize(opt==0?1:opt==1?R:n/3);
      for(int i=0;i<n;i++){
          pi[i]=(i%R)*J+i%J;
          paired[pi[i]]=(((n-i)%R)*J+(n-i)%J);
      }
      for(int i=0;i<n;i++)check(paired[paired[i]]==i);
      int part[n]{};fill(part,part+n,-1);
      for(int i=0;i<n;i++)if(part[i]<0){
          Orbit set;int k=i;
          do{part[k]=orb.size();set.at.push_back(pi[k]);k=k*u%n;}while(k!=i);
          int w=int(set.at.size());
          if(w!=1&&m==1)m=w;
          check(w==1||w==m);
          auto& g=bins[i%bins.size()];g.sites+=w;
          (w==1?g.small:g.large).emplace_back(0,int(orb.size()));
          orb.push_back(set);
      }
   }
   void start(int noisy){
      for(int h=0;h<2;h++){
          string s;cin>>s;check(s.size()==n);
          int wt=0;
          for(int i=0;i<n;i++){
             check(s[i]=='-'||s[i]=='+');
             int t=s[i]=='-'?-1:1;
             wt+=t<0;
             bins[i%bins.size()].want[h]+=t<0;
             standard[h][pi[i]]=t*S;
          }
          check(wt==(n-1)/2);
      }
      for(auto& o:orb){
         int a=o.at[0];
         for(int k:o.at)for(int h=0;h<2;h++)check(standard[h][k]==standard[h][a]);
         auto draw=[&](int h){return standard[h][a]+int(random64()%(2*noisy+1))-noisy;};
         Z r0={draw(0),draw(1)};
         for(int k:o.at)x[k]=r0;
      }
   }
   void signs(int h){
       for(auto& v0:bins){
           auto& a=v0.small;auto& b0=v0.large;
           for(auto vec:{&a,&b0}){
              for(auto& t:*vec){
                  int value=0;
                  for(int k:orb[t.second].at)value+=h?x[k].b:x[k].a;
                  t.first=value;
              }
           }
           int na=a.size(),nb=b0.size(),goal=v0.want[h],pick=0,r=0;
           if(!nb){
               check(na>=goal);
               if(goal<na)nth_element(a.begin(),a.begin()+goal,a.end());
               pick=goal;
           }else{
               sort(a.begin(),a.end());sort(b0.begin(),b0.end());
               I sums[n+1],cur=0,lowest=I(1)<<60;
               sums[0]=0;
               for(int j=0;j<nb;j++)sums[j+1]=sums[j]+b0[j].first;
               for(int k=0;k<=na;k++){
                    int left=goal-k;
                    if(0<=left&&left<=m*nb&&left%m==0&&cur+sums[left/m]<lowest){
                       lowest=cur+sums[left/m];pick=k;r=left/m;
                    }
                    if(k<na)cur+=a[k].first;
               }
               check(pick+r*m==goal);
           }
           for(auto vec:{&a,&b0}){
                int j=0;
                for(auto& t:*vec){
                    int w=j++<(vec==&a?pick:r)?-S:S;
                    for(int k:orb[t.second].at)(h?b[k].b:b[k].a)=w;
                }
           }
       }
   }
   void fwd(int sign){
      Z tmp[n];
      for(int i=0;i<R;i++)j.apply(v+i*J,tmp+i*J,1,sign);
      for(int i=0;i<J;i++)r.apply(tmp+i,v+i,J,sign);
   }
   I adjust(){
       for(int t=0;t<n;t++)v[t]={2*b[t].a-x[t].a,2*b[t].b-x[t].b};
       fwd(1);
       v[0]={S,S};
       for(int a=1;a<n;a++)if(a<paired[a]){
          auto& p=v[a];auto& r0=v[paired[a]];
          auto sq=[](Z z)->I{return I(z.a)*z.a+I(z.b)*z.b;};
          I e=sq(p)+sq(r0);
          I target=I(4*n+4)*S*S;
          if(!e){p={int(sqrt(double(target))),0};continue;}
          double scale=sqrt(double(target)/e);
          auto norm=[&](int k){return int(round(k*scale));};
          p={norm(p.a),norm(p.b)};r0={norm(r0.a),norm(r0.b)};
       }
       fwd(-1);
       I error=0;
       for(int k=0;k<n;k++){
          int u=int(divnear(v[k].a,n))-b[k].a,t=int(divnear(v[k].b,n))-b[k].b;
          error+=I(u)*u+I(t)*t;
          x[k].a+=int(divnear(I(u)*step,100));
          x[k].b+=int(divnear(I(t)*step,100));
          check(abs(x[k].a)<S*64&&abs(x[k].b)<S*64);
       }
       return error;
   }
   Score measure(){
       // Padded arrays store one and two copies, respectively.
       constexpr int L=(n+63)/64;
       Score s;
       int d[n/2]{};
       for(int row=0;row<2;row++){
           U p[2*L+1]{};
           int total=0;
           for(int i=0;i<n;i++)if((row?b[pi[i]].b:b[pi[i]].a)<0){
               ++total;
               for(int k:{i,i+n})p[k>>6]|=U(1)<<(k&63);
           }
           check(total==(n-1)/2);
           for(int i=1;i<=n/2;i++){
               int l=i&63,r=i>>6;int z=0;
               for(int k=0;k<L;k++){
                   U t=p[k];
                   if(k==L-1)t&=(U(1)<<(n%64))-1;
                   U a=p[k+r]>>l;
                   if(l)a|=p[k+r+1]<<(64-l);
                   z+=__builtin_popcountll(a&t);
               }
               d[i-1]+=z;
           }
       }
       for(int k:d){
           int u=2*k-(n-3);
           check(u%2==0);u/=2;
           s.cost+=u*u;s.failed+=u!=0;s.peak=max(s.peak,abs(u));
       }
       return s;
   }
   void run(int count,int noise){
       start(noise);
       Score record{int(1e9),0,0};int first=0,at=0;
       I energy=I(1)<<62;
       for(int i=0;i<count;i++){
          signs(0);signs(1);
          Score s=measure();
          if(!i)first=s.cost;
          if(s.cost<record.cost){record=s;at=i;copy(b,b+n,best);}
          if(!s.cost)break;
          energy=min(energy,adjust());
       }
       cout<<n<<" "<<unit<<" "<<mode<<" "<<count<<" "<<step<<" "<<noise<<" "
           <<first<<" "<<at<<" "<<record.cost<<" "<<record.failed*2<<" "<<record.peak<<" "<<energy<<"\n";
       for(int j=0;j<2;j++){
          for(int i=0;i<n;i++)cout<<((j?best[pi[i]].b:best[pi[i]].a)>0?'+':'-');
          cout<<endl;
       }
   }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);table();
    int n,h,mode,count,beta,noise;
    while(cin>>n>>h>>mode>>count>>beta>>noise>>seed){
        check(count>0&&noise>=0&&noise<=S*16);
        if(n==333)Attempt<9,37>(h,mode,beta).run(count,noise);
        else if(n==111)Attempt<3,37>(h,mode,beta).run(count,noise);
        else if(n==37)Attempt<1,37>(h,mode,beta).run(count,noise);
        else if(n==9)Attempt<9,1>(h,mode,beta).run(count,noise);
        else check(false);
    }
}
