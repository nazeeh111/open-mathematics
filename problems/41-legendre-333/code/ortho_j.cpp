#include "ortho.hpp"
#include <map>
struct Pair {int h;Vec p,r;};
static map<U,vector<Pair>> groups;
static int mode;
static U mixed,marginal,matched,used,survive;
struct Item{U d,p,r;int y,kind,next;};
static vector<Item> dict;
static int head[1594323]; // 3^13
static Six value(const Vec& p,const Vec& r){
    Six a;
    for(int j=0;j<6;j++){
       int s=gen[j];
       int t=dot(p,r,s);
       need(t==dot(r,p,s));
       a[j]=t-dot(p,p,s)-dot(r,r,s);
    }
    return a;
}
static Vec rotate(const Vec& a,int d){
    Vec y{};
    for(int i=0;i<12;i++)y[i]=a[(i+d)%12];
    y[12]=a[12];
    return y;
}
static int residue(int x){return (x%3+3)%3;}
static int code(const Vec& a){
    int t=0;
    for(int j=0;j<12;j++)t=t*3+residue(a[j]);
    need(a[12]==-5||a[12]==1||a[12]==7);
    return (a[12]+5)/6+3*t;
}
static void feed(int h,const Vec& d,U k){
   if(mode>=2)need(mass(d)==(mode==2?8:-10)&&d[12]==-1);
   else need(mass(d)==(h==0?2:-4)&&d[12]==(h==2?-1:2));
   auto it=groups.find(k);
   need(it!=groups.end());
   Six c;
   for(int j=0;j<6;j++)c[j]=dot(d,d,gen[j]);
   need(k==key(c));
   for(auto& z:it->second){
      const auto& p=z.p;
      const auto& r=z.r;
      auto want=value(p,r);
      need(k==key(want));
      need(norm2(d)+norm2(p)+norm2(r)-dot(p,r,0)==167);
      for(int l=0;l<12;l++){
         int t=0;while(t<6&&c[(t+l)%6]==want[t])++t;
         if(t<6)continue;
         ++mixed;
         Vec b=rotate(d,l),x{},y{};
         for(int j=0;j<12;j++){
            x[j]=2*b[j];
            y[j]=2*(p[j]+r[j]);
         }
         if(mode>=2)x[12]=y[12]=1;
         else{
             x[12]=h==0?1:h==1?-5:7;
             y[12]=h==0?1:3+2*(p[12]+r[12]);
         }
         int w=code(x);
         dict.push_back({pack(b),pack(p),pack(r),code(y),h,head[w]});
         need(dict.size()<2000000000);
         head[w]=int(dict.size())-1;
      }
   }
}
static void test(const Vec& X,const Vec& Y,int u,int v,const Item& z,int swapped){
    ++matched;
    auto d=unpack(z.d),p=unpack(z.p),r=unpack(z.r);
    Vec x=rotate(X,u),y=rotate(Y,v);
    int x0=0;
    for(int i=0;i<13;i++){
       int a=x[i]-2*d[i],b=y[i]-2*(p[i]+r[i]);
       need(a%3==0&&b%3==0);
       a/=3;b/=3;
       if(abs(a)>3||abs(a+2*d[i])>3||abs(b)>3||abs(b+2*p[i])>3||abs(b+2*r[i])>3)return;
       x0+=(i<12?3:1)*((x[i]+12)%4==1?1:-1);
    }
    ++used;
    if(mode==0?(x0!=-11&&x0!=1):x0!=(mode==2?5:-7))return;
    ++survive;
    cout<<"pair "<<marginal<<" "<<swapped<<" "<<u<<" "<<v<<" "<<z.kind<<" "<<x0
        <<" "<<z.d<<" "<<z.p<<" "<<z.r;
    for(int i:x)cout<<" "<<i;
    for(int i:y)cout<<" "<<i;
    cout<<"\n";
}
// Try all relative orientations from the catalogue, including ties.
static void lookup(const Vec& x,const Vec& y,int swapped){
    int a[12],b[12];
    for(int j=0;j<12;j++){a[j]=code(rotate(x,j));b[j]=code(rotate(y,j));}
    for(int j=0;j<12;j++){
       for(int t=head[a[j]];t>=0;t=dict[t].next){
          const auto& e=dict[t];
          for(int l:{j,(j+6)%12})if(b[l]==e.y)test(x,y,j,l,e,swapped);
       }
    }
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 need(argc==2);prepare();mode=atoi(argv[1]);need(mode>=0&&mode<4);
 fill(head,head+1594323,-1);
 int n,h;U a,b,k;
 need(bool(cin>>n)&&n>0);
 for(int i=0;i<n;i++){
    need(bool(cin>>h>>a>>b>>k)&&h>=0&&h<=2);
    auto r=unpack(a),p=unpack(b);
    if(mode<2){
       need((h==0)==(mode==0));
       need(mass(r)==-14&&mass(p)==(h==0?-11:-5));
    }else{
       need(h==mode-1);
       need(mass(r)==(mode==2?-11:-9)&&mass(p)==(mode==2?-2:-7));
       need(mode==2?(r[12]==-2&&p[12]==-2):(r[12]==0&&p[12]==2));
    }
    groups[k].push_back({h,p,r});
 }
 int l;need(bool(cin>>l)&&l>=0);
 for(int i=0;i<l;i++){
    need(bool(cin>>h>>a>>k));
    need(mode>=2?h==(mode==2?2:4):(h>=0&&h<=2&&((h==0)==(mode==0))));
    feed(h,unpack(a),k);
 }

 Vec x,y;
 while(cin>>x[12]){
    for(int i=0;i<12;i++)need(bool(cin>>x[i]));
    char c;need(bool(cin>>c)&&c=='|'&&bool(cin>>y[12]));
    for(int i=0;i<12;i++)need(bool(cin>>y[i]));
    if(mode!=1){
       if(y[12]==1&&x[12]==1){lookup(x,y,0);lookup(y,x,1);}
    }else{
       if(x[12]!=1)lookup(x,y,0);
       if(y[12]!=1)lookup(y,x,1);
    }
    marginal++;
 }
 need(marginal==1777795);
 cout<<"done "<<mode<<" "<<n<<" "<<l<<" "<<mixed<<" "<<marginal<<" "<<matched<<" "<<used<<" "<<survive<<endl;
}
