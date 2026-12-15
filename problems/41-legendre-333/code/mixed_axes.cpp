// Mixed signs. A is even in j, B has multiplier 10, 121 or 211.
// Input graph6-input.txt. Arguments: template, graph, profile.
#include "trits.hpp"

static int graph,profile;
static Y goal;
static void read_case(int x){
    need(x>=0&&x<22);id=x;
    string p,q;
    for(int i=0;i<=x;i++)need(bool(cin>>p>>q));
    need(p.size()==39&&q.size()==39&&p.substr(0,18)==p.substr(18,18));
    need(graph>=0&&graph<=2&&profile>=0&&profile<(graph?2:4));
    if(!graph)need(q[38]=='3');
    int index[37]{};
    index[0]=12;
    for(int j=1,k=0;k<36;k++,j=j*2%37)index[j]=k%12;
    for(int i=0;i<111;i++){
        int j=i%37;
        R[i]=2*(p[3*index[j]+i/37]-'0')-3;
        if(abs(R[i])==1&&j<=18)ev.push_back(i);
    }
    pow3[0]=1;for(int i=1;i<=19;i++)pow3[i]=3*pow3[i-1];
    need(R[0]==1&&R[37]==-3&&R[74]==3);
    goal=profile<2?Y{7,-5,1,-11,-5,1,17,-5,1}:Y{-1,-5,1,1,-5,1,13,-5,1};
    if(profile%2)swap(goal[3],goal[6]);
}

static vector<S> constant,variable;
static int m,h;

static V low(const S& e){
 V out;
 for(int x=0;x<6;x++){
    int j=1<<x;
    int u=moment(e,1,j);
    for(int d:{10,26})out.push_back(mod(moment(e,1,d*j%37)-u));
 }
 for(int t=0;t<3;t++){
    int u=0;for(int j=t*37;j<(t+1)*37;j++)u+=R[j]*e[j];
    out.push_back(mod(u));
 }
 return out;
}
static V targets(){
 V out;
 for(int x=0;x<6;x++){
    int j=1<<x,k=0;
    for(int i=0;i<111;i++)k+=R[i]*R[nxt(i,1,j)];
    out.push_back(mod(graph*k));out.push_back(mod(2*graph*k));
 }
 for(int i=0;i<3;i++)out.push_back(mod(goal[i+3]-goal[i+6]));
 return out;
}
static int second(const S& e,int h,int d,int l=0){
 int t=0;
 for(int i=0;i<111;i++){
    int j=nxt(i,h,d);
    int u=e[j]-e[i]-(i/37+h>=3)-l;
    t+=R[i]*R[j]*u*u;
 }
 return mod(t);
}
static U high(const S& e){
 V out;
 for(int t:{0,1})for(int x=0;x<6;x++){
    int j=1<<x;
    int u=second(e,t,j);
    out.push_back(mod(second(e,t,10*j%37,graph*t)-u));
    out.push_back(mod(second(e,t,26*j%37,2*graph*t)-u));
 }
 for(int t=0;t<3;t++){
    int x=-goal[t+3]-goal[t+6];
    for(int j=t*37;j<(t+1)*37;j++)x+=R[j]*e[j]*e[j]+2*(abs(R[j])==1?R[j]:R[j]/3);
    out.push_back(mod(x));
 }
 return pack(out);
}
static S base;
static unsigned pos,neg0;
static int wanthi,wantlo;
static void partition(){
 vector<S> b;
 for(int i=0;i<3;i++){
   if(abs(R[37*i])==1){S a{};a[37*i]=1;constant.push_back(a);}
   for(int j=1,k=0;k<6;k++,j=j*2%37){
      if(abs(R[37*i+j])!=1)continue;
      S a{};
      for(int z=0,v=j;z<3;z++,v=v*10%37){
          S f{};
          f[37*i+v]=f[37*i+37-v]=1;
          a=add(a,f);
          if(z)b.push_back(f);
      }
      constant.push_back(a);
   }
 }
 need(constant.size()+b.size()==ev.size());
 // The fixed negative central sign in t=0 is at k=0.
 constant.erase(constant.begin());
 Mat t;for(auto& x:b)t.push_back(low(x));
 Sys s(transpose(t));
 auto sol=s.solve(targets());
 need(!sol.empty());base=lin(b,sol);
 for(auto& v:s.nullspace())variable.push_back(lin(b,v));
 m=constant.size();h=variable.size();
 need(m<=16&&h<=18&&low(base)==targets());
 for(auto& v:constant)need(low(v)==V(15));
 int base0=1,q=0;
 for(int j=1,r=0;r<6;r++,j=2*j%37){
    int a=R[j];base0+=6*(abs(a)==1?a:a/3);
    if(abs(a)==1){
        (a>0?pos:neg0)|=1u<<(2*q);q++;
    }
 }
 wantlo=20;wanthi=-20;
 for(int i=0;i<3;i++){
    int t=base0-goal[3*i]-2*(i==0);
    need(t%4==0);
    wantlo=min(wantlo,t/4);wanthi=max(wanthi,t/4);
 }
}
static U counter[20],tried,candidates,exact,representatives,filtered,margins;

static void finish(const S& e){
 need(high(e)==0&&low(e)==targets());
 // Test the actual symmetry of the periodic differences.
 U w[9]{};Y totals{};
 for(int r=0;r<9;r++)for(int j=0;j<37;j++){
    int ix=(r%3)*37+j;
    int b=R[ix];
    int v=abs(b)==3?b/3:(e[ix]==r/3?-b:b);
    if(v<0)w[r]|=1ULL<<j;
    totals[r]+=v;
 }
 if(totals!=goal)return;
 ++margins;
 for(int d=0;d<=4;d++)for(int a=0;a<6;a++){
    int p=1<<a,q=-1,s=d;
    for(int u:{1,10,26}){
       int v=0,t=u*p%37;
       for(int i=0;i<9;i++){
          U z=w[(i+s)%9];
          v+=__builtin_popcountll(w[i]&((z<<t)|(z>>(37-t))));
       }
       s=s*(1+3*graph)%9;
       if(q==-1)q=v;
       else if(q!=v)return;
    }
 }
 ++exact;cout<<"solution "<<id<<" ";
 for(int i=0;i<333;i++)cout<<(w[i%9]>>(i%37)&1?'-':'+');
 cout<<endl;
}
static U nulls[19];
static S current;
static void outsol(int k,U value){
 if(!k){
    ++candidates;
    auto e=current;
    for(int i=0;i<m;i++)if(digit(value,i))e=add(e,constant[i],digit(value,i));
    finish(e);return;
 }
 outsol(k-1,value);outsol(k-1,plus3(value,nulls[k-1]));outsol(k-1,plus3(value,negative(nulls[k-1])));
}
struct Data{
 U y[19]{},f=0,code=0;
 S e{};
};
static vector<Data> group[3];
static vector<U> join[3];
static int lens[3];

static U bil[18][18],mat[18][20],mono[18],rotkey[18];
static U cross(U a,U b,U c){return plus3(plus3(a,b),c);}

static U rotation_key(const S& e){
 // Up to adding a constant per orbit. A nonzero second difference
 // gives one free rotation setting the first difference to zero.
 U res=0;int t=0;
 for(int i=0;i<3;i++)for(int j=1,k=0;k<6;k++,j=j*2%37){
    if(abs(R[37*i+j])!=1)continue;
    int u=e[37*i+j],v=e[37*i+10*j%37],w=e[37*i+26*j%37];
    res|=lane(2*t,mod(v-u))|lane(2*t+1,mod(u+v+w));
    t++;
 }
 need(t<=16);
 return res;
}
static U fun(const S& u){return plus3(high(add(base,u)),negative(high(base)));}
static void setup(){
 U col[19]; for(int j=0;j<m;j++)col[j]=fun(constant[j]);
 for(int i=0;i<h;i++){mono[i]=fun(variable[i]);rotkey[i]=rotation_key(variable[i]);}
 for(int i=0;i<h;i++){
    for(int j=0;j<h;j++)bil[i][j]=cross(fun(add(variable[i],variable[j])),negative(mono[i]),negative(mono[j]));
    for(int j=0;j<m;j++)mat[i][j]=cross(fun(add(variable[i],constant[j])),negative(mono[i]),negative(col[j]));
 }
 for(int c=0;c<3;c++){
    int a=6*c;
    lens[c]=pow3[min(6,max(0,h-a))];
    group[c].resize(lens[c]);
    if(!c){
        auto& t=group[c][0];t.code=rotation_key(base);t.f=high(base);t.e=base;
        for(int i=0;i<m;i++)t.y[i]=col[i];
    }
    for(int r=1;r<lens[c];r++){
      int col=0,t=r;
      while(t%3==0)t/=3,++col;
      int old=r-pow3[col];
      auto& s=group[c][r];s=group[c][old];
      s.f=plus3(s.f,mono[a+col]);
      s.code=plus3(s.code,rotkey[a+col]);
      s.e=add(s.e,variable[a+col]);
      for(int j=0,u=old;u;j++,u/=3)s.f=plus3(s.f,sc(bil[a+col][a+j],u%3));
      for(int j=0;j<m;j++)s.y[j]=plus3(s.y[j],mat[a+col][j]);
    }
 }
 for(int a=0;a<3;a++){
   int b=(a+1)%3,c=(a+2)%3;
   join[a].resize(lens[b]*lens[c]);
   for(int i=0;i<lens[b];i++){
       U v[6]={};
       for(int k=0,z=i;z;++k,z/=3)for(int j=0;j<min(6,h-6*c);j++)
          v[j]=plus3(v[j],sc(bil[6*b+k][6*c+j],z%3));
       for(int j=0;j<lens[c];j++){
          U t=0;
          for(int r=0,n=j;n;n/=3,r++)t=plus3(t,sc(v[r],n%3));
          join[a][i*lens[c]+j]=t;
       }
   }
 }
}
static void solve(int X,int Y,int Z){
 const auto& a=group[0][X];const auto& b=group[1][Y];const auto& c=group[2][Z];
 U k=cross(a.code,b.code,c.code);
 unsigned f=unsigned(k|(k>>32));
 if(!f)return;
 unsigned d=f&0xaaaaaaaa;
 if(d&&(f&(1u<<(__builtin_ctz(d)-1))))return;
 ++representatives;
 // Each signed orbit supplies a constant triple, a 2+1 split, or
 // three different labels. Check a necessary interval for t=0 totals.
 unsigned unbal=d>>1,bal=(f&0x55555555)&~unbal;
 int best=__builtin_popcount(pos&bal)-__builtin_popcount(neg0&bal);
 auto upper=[&](unsigned v){return 3*__builtin_popcount(v&~(unbal|bal))+2*__builtin_popcount(v&unbal);};
 if(best+upper(pos)<wanthi||best-upper(neg0)>wantlo)return;
 ++filtered;
 U rhs=cross(a.f,b.f,c.f);
 rhs=plus3(rhs,cross(join[2][X*lens[1]+Y],join[0][Y*lens[2]+Z],join[1][Z*lens[0]+X]));
 U basis[27]={},coeff[27];
 int free=0;
 for(int i=0;i<m;i++){
    U v=cross(a.y[i],b.y[i],c.y[i]),w=lane(i);
    while(v){
       int j=first(v),d=digit(v,j);
       if(!basis[j]){basis[j]=sc(v,d);coeff[j]=sc(w,d);break;}
       v=plus3(v,sc(basis[j],3-d));w=plus3(w,sc(coeff[j],3-d));
    }
    if(!v)nulls[free++]=w;
 }
 ++counter[m-free];
 U w=0;
 while(rhs){
   int j=first(rhs);
   if(!basis[j])return;
   int v=3-digit(rhs,j);
   rhs=plus3(rhs,sc(basis[j],v));w=plus3(w,sc(coeff[j],v));
 }
 ++tried;
 current=add(add(a.e,b.e),c.e);outsol(free,w);
}
int main(int argc,char**argv){
 need(argc==4||argc==6);graph=atoi(argv[2]);profile=atoi(argv[3]);read_case(atoi(argv[1]));
 partition();setup();
 cout<<"size "<<id<<" "<<graph<<" "<<profile<<" "<<m<<" "<<h<<endl;
 // Optional half-open slice of the outer loop, for long cases.
 int begin=4==argc?0:atoi(argv[4]),end=4==argc?lens[0]:atoi(argv[5]);
 need(0<=begin&&begin<end&&end<=lens[0]);
 for(int x=begin;x<end;x++)for(int y=0;y<lens[1];y++)for(int z=0;z<lens[2];z++)
    solve(x,y,z);
 cout<<"totals "<<id<<" "<<representatives<<" "<<filtered<<" "<<tried<<" "<<candidates<<" "<<margins<<" "<<exact<<endl;
 cout<<"ranks";for(int i=0;i<=m;i++)cout<<" "<<counter[i];cout<<endl;
}
