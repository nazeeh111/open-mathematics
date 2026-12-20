// Extra mixed targets: the partner's 37-margin and mixed value
// can have different centers. Fix only their common residues mod three.
// Mixed projections with independent centers. Fix U = R+P and
// solve the skew equations for R over F_10007, checking all pivots.
#include "ortho.hpp"
#include <set>
#include <map>
static constexpr int mod=10007;
static int inv[mod];
static int low[13][13],hi[13][13],loend[13],hiend[13];
static int m=0,n=0,lab=0,necklace=0;
static U counter0[10];
static set<U> wanted;
static int sign(int a){return (a%mod+mod)%mod;}
static Vec w,r;
static void finish(){
   ++counter0[3];
   Vec p;for(int i=0;i<13;i++)p[i]=w[i]-r[i];
   need(mass(p)==n&&mass(r)==m);
   if(norm2(r)+norm2(p)-dot(r,p,0)>163)return;
   ++counter0[4];
   Six v;
   for(int t=0;t<6;t++){
       int j=gen[t];int z=dot(r,p,j);need(z==dot(p,r,j));
       v[t]=z-dot(p,p,j)-dot(r,r,j);
   }
   auto a=key(v);
   if(!wanted.count(a))return;
   for(int i=0;i<13;i++){
      need(abs(r[i])<=3&&abs(p[i])<=3&&abs(p[i]-r[i])<=3);
   }
   ++counter0[5];
   cout<<"v "<<lab<<" "<<pack(r)<<" "<<pack(p)<<" "<<a<<"\n";
}
struct Sys{
    int a[7][13]{};
    int j[12]{},l[12]{},h[12]{};


    void solve(int b){
       // R unknown. Six skew equations plus its sum.
       int c=0;
       for(int t=4;t>=1;t--)for(int i=0;i<12;i++){
           int k=6+w[i],x=low[i][k],y=hi[i][k];
           need(1<=y-x+1&&y-x+1<=4);
           if(y-x+1==t){
              j[c]=i;l[c]=x;h[c]=y;c++;
           }
       }
       need(c==12);
       int pos[12];for(int i=0;i<12;i++)pos[j[i]]=i;
       for(int t=0;t<6;t++){
           int d=gen[t];
           for(int i=1;i<37;i++)a[t][pos[ix[i]]]+=w[ix[(i+d)%37]]-w[ix[(37+i-d)%37]];
           for(int k=0;k<12;k++)a[t][k]=sign(a[t][k]);
           a[t][12]=sign(b*(w[(t+6)%12]-w[t]));
       }
       for(int k=0;k<12;k++)a[6][k]=1;
       a[6][12]=sign((m-b)/3);
       for(int t=0;t<7;t++){
           int row=t,z=t;
           for(;z<12;z++){
               row=t;while(row<7&&!a[row][z])row++;
               if(row<7)break;
           }
           need(z<12);
           if(z!=t){
               swap(j[z],j[t]);swap(l[z],l[t]);swap(h[z],h[t]);
               for(auto& u:a)swap(u[z],u[t]);
           }
           if(row!=t)swap(a[t],a[row]);
           int t0=inv[a[t][t]];
           for(int i=t;i<=12;i++)a[t][i]=a[t][i]*t0%mod;
           for(int k=0;k<7;k++)if(k!=t&&a[k][t]){
               int z0=mod-a[k][t];a[k][t]=0;
               for(int i=t+1;i<=12;i++)a[k][i]=(a[k][i]+z0*a[t][i])%mod;
           }
       }
       ++counter0[2];r[12]=b;
       for(int x=l[7];x<=h[7];x++)for(int y=l[8];y<=h[8];y++)
         for(int z=l[9];z<=h[9];z++)for(int u=l[10];u<=h[10];u++)for(int v=l[11];v<=h[11];v++){
             bool ok=true;
             for(int k=6;k>=0;k--){
                auto& q=a[k];int val=sign(q[12]-q[7]*x-q[8]*y-q[9]*z-q[10]*u-q[11]*v+3)-3;
                if(val<l[k]||val>h[k]){ok=false;break;}
                r[j[k]]=val;
             }
             if(ok){
                r[j[7]]=x;r[j[8]]=y;r[j[9]]=z;r[j[10]]=u;r[j[11]]=v;
                finish();
             }
         }
    }
};
static int lastmin[13],lastmax[13];
static void gen0(int i,int rem,int e){
    if(rem<lastmin[i]||rem>lastmax[i]||e>652)return;
    if(i==12){
        ++counter0[0];
        if(necklace){
            Vec a=w;
            for(int k=1;k<12;k++){rotate(a.begin(),a.begin()+1,a.begin()+12);if(a<w)return;}
        }
        ++counter0[1];
        for(int b=low[12][6+w[12]];b<=hi[12][6+w[12]];b++)if((m-b)%3==0){
             Sys s;s.solve(b);
        }
        return;
    }
    for(int t=loend[i];t<=hiend[i];t++)if(low[i][6+t]<=hi[i][6+t]){
        w[i]=t;
        gen0(i+1,rem-t,e+3*t*t);
    }
}
int main(){
   ios::sync_with_stdio(false);cin.tie(nullptr);prepare();
   inv[1]=1;
   for(int i=2;i<mod;i++)inv[i]=mod-(mod/i)*inv[mod%i]%mod;
   int nt;
   while(cin>>lab>>m>>n>>necklace>>nt){
       fill(counter0,counter0+10,0);
       wanted.clear();
       for(int i=0;i<nt;i++){U u;need(bool(cin>>u));wanted.insert(u);}
       for(int i=0;i<13;i++){
           loend[i]=7;hiend[i]=-7;
           for(int t=-6;t<=6;t++){
               int a,b;need(bool(cin>>a>>b));low[i][6+t]=a;hi[i][6+t]=b;
               if(a<=b){loend[i]=min(loend[i],t);hiend[i]=max(hiend[i],t);}
           }
       }
       for(int i=11;i>=0;i--){
           lastmin[i]=lastmin[i+1]+loend[i];lastmax[i]=lastmax[i+1]+hiend[i];
       }
       for(int a=loend[12];a<=hiend[12];a++)if(low[12][6+a]<=hi[12][6+a]&&(m+n-a)%3==0){
           w[12]=a;gen0(0,(m+n-a)/3,a*a);
       }
       cout<<"done "<<lab;
       for(int i=0;i<6;i++)cout<<" "<<counter0[i];
       cout<<endl;
   }
   need(cin.eof());
}
