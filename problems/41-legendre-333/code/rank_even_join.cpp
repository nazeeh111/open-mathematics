#include "rank_even.hpp"
#include <ctime>
#include <fstream>
// D = -501 times the inverse of the basis formed by rows.
struct Form {
    V B[36],C[36];
    I length[36],mu[36][36]{};
    void read(){
        for(int i=0;i<36;i++){
            for(int& a:B[i])need(bool(cin>>a)&&abs(a)<32);
            need(bool(cin>>length[i])&&length[i]>S&&length[i]<=64*S);
            for(int j=0;j<i;j++)need(bool(cin>>mu[i][j])&&abs(mu[i][j])<=S);
        }
        for(auto& r:C)for(int& a:r)need(bool(cin>>a)&&abs(a)<10000);
        for(int i=0;i<36;i++)for(int j=0;j<36;j++){
            int z=0;for(int k=0;k<36;k++)z+=C[i][k]*B[k][j];
            need(z==(i==j?-501:0));
        }
    }
    V residue(const V& r){
        V w{};
        for(int i=0;i<36;i++)if(r[i])for(int j=0;j<36;j++)w[j]+=r[i]*C[i][j];
        for(int& x:w){need(x%3==0);x=md(x/3);}
        return w;
    }
};
Form F[3];
struct Center{
    D c{};V sh{},offset{};int limit;
    void read(){
        int m=0;
        for(int& x:c)need(bool(cin>>x));
        for(int t=0;t<3;t++){
            m+=norm(c[2*t],c[2*t+1]);
            for(int i=0;i<6;i++)for(int h=0;h<2;h++)sh[6*t+i+18*h]=3*c[2*t+h];
        }
        need(1<=m&&m<=3);
        limit=3*((83-m)/2);
        for(int& x:offset)need(bool(cin>>x)&&abs(x)<100*S);
    }
};
static vector<Center> centers;
static V row[3];
static I count2,leaves2,b2,both,nct,count3,leaves3,b3,triple,letters,hits;
static int tag,serial,qn[3];
static bool possible_word(const V& x){
    for(int i=0;i<18;i++){
       int a=x[i],b=x[i+18];
       if(abs(a)>3||abs(b)>3||abs(a-b)>3)return false;
    }
    int mask=3;
    for(int i=0;i<6;i++){
        int k=0;
        for(int t=0;t<3;t++)k=absorb(k,x[6*t+i],x[6*t+i+18]);
        int u=possible[k]+2*possible[49*49*49-1-k];
        if(i%2)u=((u&1)<<1)+(u>>1);
        mask&=u;if(!mask)return false;
    }
    return true;
}
static int length(const V& u){
    I val=0;for(int i=0;i<18;i++){
        need(abs(u[i])<20000&&abs(u[i+18])<20000);
        val+=norm(u[i],u[i+18]);
    }
    return int(min<I>(val,1000000));
}
static void all_vectors(const Center& c){
    ++triple;
    int signs=3,m=0;string s;
    for(int i=0;i<6;i++)for(int k=0;k<3;k++){
        int sum=0,non=0;
        for(int t=0;t<3;t++){
           P a{};
           for(int j=0;j<3;j++)a=add(a,phase(P{row[j][6*t+i],row[j][6*t+i+18]},md(-k*j)));
           need(a[0]%3==0&&a[1]%3==0);
           int x=a[0]/3,y=a[1]/3;
           if(norm(x,y)>1)return;
           non+=norm(x,y);sum+=md(x+y);
           s.push_back('A'+code(x,y));
        }
        m+=non;
        int a=int(!non||sum==3)+2*int(!non||3*non-sum==3);
        if(i%2)a=((a&1)<<1)+(a>>1);
        signs&=a;if(!signs)return;
    }
    need(qn[0]+qn[1]+qn[2]==3*m);
    ++letters;
    if(!short9(c.c,row[0].data()))return;
    ++hits;
    cout<<"hit "<<tag<<" "<<serial<<" "<<signs;
    for(int x:c.c)cout<<" "<<x;
    cout<<" "<<s<<" "<<qn[0]<<" "<<qn[1]<<" "<<qn[2]<<endl;
}
template<bool second> struct Search {
   int e,lo,hi;
   V coeff{},res{},off{},sh{};
   Form* v;
   Center const* c;
   void done();
   void visit(int j,I budget,I err){
       if(j<0){done();return;}
       if(second)count2++;else count3++;
       I z=off[j];
       for(int i=j+1;i<36;i++)z+=I(coeff[i])*v->mu[i][j];
       need(abs(z)<(1LL<<36));
       I h=v->length[j],a=z+S*res[j];
       int initial=int((a<=0?(-a+3*S/2)/(3*S):-((a+3*S/2)/(3*S)))*3+res[j]);
       for(int s:{1,-1})for(int t=initial-(s<0?3:0);;t+=3*s){
           I r=max(I(0),abs(z+I(S)*t)-err);
           if(r>20*S)break;
           I delta=(r*r*h)>>32;
           if(delta>budget)break;
           need(abs(t)<10000);
           coeff[j]=t;
           visit(j-1,budget-delta,err+abs(t));
       }
   }
   V raw(){
       V x=sh;
       for(int i=0;i<36;i++)if(coeff[i])
           for(int j=0;j<36;j++)x[j]+=coeff[i]*v->B[i][j];
       return x;
   }
};
template<> void Search<false>::done(){
    ++leaves3;
    V x=raw();int q=length(x);
    if(q<lo||q>hi)return;
    ++b3;qn[e]=q;row[e]=x;
    all_vectors(*c);
}
static void third(int e,const Center& c,int l,int h){
    if(l>h||h<0)return;
    Search<false> z;z.lo=l;z.hi=h;z.e=e;z.c=&c;z.v=&F[e];
    V x{};
    if(!e){z.off=c.offset;z.sh=c.sh;}
    for(int i=0;i<36;i++)x[i]=-row[(e+1)%3][i]-row[(e+2)%3][i]-z.sh[i];
    z.res=z.v->residue(x);
    ++nct;
    z.visit(35,2LL*S*h,1);
}
template<> void Search<true>::done(){
    ++leaves2;
    V u=raw(),x;
    for(int i=0;i<18;i++){
       int a=u[i],b=u[i+18];
       need((a+b)%3==0);
       x[i]=(a+b)/3;x[i+18]=(2*b-a)/3;
    }
    int q=length(x);if(q<lo||q>hi)return;
    ++b2;if(!possible_word(x))return;
    ++both;qn[e]=q;row[e]=x;
    if(tag){
       auto& c=centers[0];
       third(3-e,c,q+(e==2),c.limit-qn[0]-q);
    }else{
       for(auto& c:centers)third(0,c,(c.limit==123?42:41),c.limit-qn[1]-q);
    }
}
void secondstep(int e,int l,int h){
    if(l>h)return;
    Search<true> z;z.lo=l;z.hi=h;z.e=e;z.v=&F[e];
    const V& x=row[tag?0:1];
    V y;
    for(int i=0;i<18;i++){
       int a=x[i],b=x[i+18];y[i]=2*a-b;y[i+18]=a+b;
    }
    z.res=z.v->residue(y);
    z.visit(35,6LL*S*h,0);
}

// The quotient by (1-omega) of the column module has three
// ternary coordinates per column. Rotating by 2^6 on j adds
// a common phase, as does a translation by 3 on r.
static int mode,lower,upper;
using Code=array<unsigned char,18>;
struct Map {
    int index[18],let[18][49];
    void init(int k,int l){
        int h=(1<<k)%9;
        for(int r=0;r<3;r++){
           int p=(h*r+l)%9,q=(h*(r+3)+l)%9;
           for(int i=0;i<6;i++){
              int j=(i+k)%6+6*(p%3),v=(k%2?2:1)*((i+k)/6);
              index[j]=6*r+i;
              for(int c=0;c<49;c++){
                 P u=decode(c);int a[3]{};
                 a[(p/3+v)%3]+=u[0];a[(q/3+v)%3]+=u[1];
                 let[j][c]=code(a[0]-a[2],a[1]-a[2]);
              }
           }
        }
    }
    Code operator()(const Code& in)const{
       Code w;
       for(int i=0;i<18;i++)w[i]=let[i][in[index[i]]];
       return w;
    }
};
static Map maps[2][27];
static V unpack(const Code& w){
    V a;
    for(int j=0;j<18;j++){
        a[j]=w[j]/7-3;a[j+18]=w[j]%7-3;
    }
    return a;
}
static int checksum(const Code& x){
    int m=0;
    for(int j=0;j<6;j++){
       int r=letter(x[j]),s=letter(x[j+6]);
       int z=md(x[j]%7+x[j+6]%7+x[j+12]%7);
       m=27*m+9*r+3*s+z;
    }
    return m;
}
static int orbit(const Code& w,int odd){
    int key=400000000;
    for(int j=0;j<27;j+=9)for(int l=0;l<3;l++)key=min(key,checksum(maps[odd][j+l](w)));
    return key;
}
struct Item{
   int key;
   Code w;
   unsigned char q;
   bool operator<(const Item& b)const{return key<b.key;}
};
static vector<Item> table;
static I pairs0=0,buckets=0;
static void prepare(const char* file){
   for(int k=0;k<6;k++)for(int l=0;l<9;l++)maps[k%2][k/2*9+l].init(k,l);
   if(mode==2)return;
   ifstream src(file);string t,seq;
   int count=0;
   while(src>>t){
      if(t=="done"){
         string a;int64_t k=-1;
         while(src>>a)k=stoll(a);
         need(k==count);break;
      }
      int q=stoi(t),sg;
      need(bool(src>>sg>>seq)&&seq.size()==18&&q>=lower&&q<=upper);
      Code w;
      for(int j=0;j<18;j++){
         int x=seq[j]-'A';need(x>=0&&x<=48);w[j]=x;
      }
      table.push_back({orbit(w,0),w,(unsigned char)q});count++;
   }
   need(t=="done"&&count>0);
   sort(table.begin(),table.end());
}
static void pair_tables(const Code& a,int e,int lo,int hi){
   if(mode==2){
       if(hi>=46)secondstep(e,max(lo,46),hi);
       return;
   }
   lo=max(lo,lower);hi=min(hi,upper);
   if(lo>hi)return;
   int odd=e==2;
   int key=orbit(a,odd),s=checksum(a);
   auto start=lower_bound(table.begin(),table.end(),Item{key,{},0});
   for(auto it=start;it!=table.end()&&it->key==key;it++){
      int q=it->q;
      if(q<lo||q>hi)continue;
      ++buckets;
      Code seen[27];int n=0;
      for(auto& op:maps[odd]){
          Code x=op(it->w);
          if(checksum(x)!=s)continue;
          if(find(seen,seen+n,x)!=seen+n)continue;
          seen[n++]=x;
          ++pairs0;
          qn[e]=q;row[e]=unpack(x);
          if(tag){
             auto& c=centers[0];third(3-e,c,q+(e==2),c.limit-qn[0]-q);
          }else{
             for(auto& c:centers)third(0,c,c.limit==123?42:41,c.limit-qn[1]-q);
          }
      }
      need(n>0);
   }
}
int main(int argc,char** argv){
    need(argc==3);mode=atoi(argv[1]);need(mode>=0&&mode<=2);lower=mode?41:0;upper=mode?45:40;prepare(argv[2]);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int num;need(bool(cin>>tag>>num));
    for(auto& f:F)f.read();
    centers.resize(num);for(auto& c:centers)c.read();
    columns();nine();
    int q,sign,n=0;
    while(cin>>q>>sign){
       serial=n;
       string s;need(bool(cin>>s)&&s.size()==18);
       V& x=row[tag?0:1];
       for(int i=0;i<18;i++){
          P u=decode(s[i]-'A');x[i]=u[0];x[i+18]=u[1];
       }
       need(q==length(x)&&possible_word(x));n++;
       qn[tag?0:1]=q;
       Code w;for(int l=0;l<18;l++)w[l]=s[l]-65;
       if(tag){
          int m=(centers[0].limit-q)/2;
          pair_tables(w,1,0,m);pair_tables(w,2,0,m);
       }else pair_tables(w,2,q,81-q);
    }
    cout<<"done "<<tag<<" "<<n<<" "<<count2<<" "<<leaves2<<" "<<b2<<" "<<both<<" "<<nct<<" "
        <<count3<<" "<<leaves3<<" "<<b3<<" "<<buckets<<" "<<pairs0<<" "<<triple<<" "<<letters<<" "<<hits<<endl;
    cerr<<clock()*1./CLOCKS_PER_SEC<<endl;
}
