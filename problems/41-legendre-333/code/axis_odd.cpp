// Phase search when the odd part under j -> -j is nonzero.
#include "trits.hpp"

using W=array<U,9>;
// Forty trits. lo, hi mark the coordinates equal to 1 or 2.
struct Block {
 U lo=0,hi=0;
 Block operator-()const{return {hi,lo};}
 Block operator+(Block a)const{
    U m=~(lo|hi),n=~(a.lo|a.hi);
    return {(m&a.lo)|(lo&n)|(hi&a.hi),(m&a.hi)|(hi&n)|(lo&a.lo)};
 }
 Block operator-(Block a)const{return *this+(-a);}
 Block operator*(int v)const{return !v?Block{}:v==1?*this:-*this;}
 explicit operator bool()const{return lo|hi;}
 int pivot()const{return __builtin_ctzll(lo|hi);}
 int get(int i)const{return ((lo>>i)&1)+2*((hi>>i)&1);}
 void put(int i,int d){
    if(mod(d)==1)lo|=1ULL<<i;
    if(mod(d)==2)hi|=1ULL<<i;
 }
};
static constexpr U mask=(1ULL<<37)-1;
static int corr(const W& w,int h,int d){
 int t=0;
 for(int r=0;r<9;r++){
    U v=w[(r+h)%9];
    t+=__builtin_popcountll((w[r]^((v>>d)|(v<<(37-d))))&mask);
 }
 return 333-2*t;
}
static W signs(const S& x,Y& y){
 W v{};y={};
 for(int r=0;r<9;r++)for(int j=0;j<37;j++){
   int i=37*(r%3)+j,z=R[i];
   int a=abs(z)==3?z/3:(x[i]==r/3?-z:z);
   if(a<0)v[r]|=1ULL<<j;
   y[r]+=a;
 }
 return v;
}
static W restore(const T& a,const Y& x){
 W w{};Y y{};
 for(int t=0;t<3;t++){
    int v=a[t];
    for(int b=0;b<=6;b++){
       int l=(b==6?12:b),goal=2*(codes[id][3*l+t]-'0')-3;
       vector<T> ways;
       for(int i:{-1,1})for(int j:{-1,1})for(int k:{-1,1})if(i+j+k==goal)ways.push_back({i,j,k});
       auto z=ways[v%ways.size()];v/=int(ways.size());
       for(int a=0,j=b==6?0:1<<b;a<(b==6?1:6);++a,j=j*11%37){
          for(int k=0;k<3;k++){
             int r=t+3*k;
             if(z[k]<0)w[r]|=1ULL<<j;
             y[r]+=z[k];
          }
       }
    }
    need(!v);
 }
 need(y==x);
 return w;
}

static bool physical;
static int L(const W& w,int h,int d){
 return mod(corr(w,h+3,d)-corr(w,h+6,d));
}
// In the second run form all constraints from actual sign arrays,
// including the inhomogeneous terms. Use the opposite pivot order.
static V probe(const S& x){
 Y y;W w=signs(x,y);
 V v;
 for(int j=0;j<=18;j++)v.push_back(L(w,1,j));
 for(int t=0;t<3;t++)v.push_back(mod(y[t+3]-y[t+6]));
 for(int d=1;d<=18;d++)v.push_back(mod(corr(w,1,d)-corr(w,1,37-d)));
 return v;
}
static vector<S> odd_kernel(){
 auto b=basis(true);Mat a;
 reverse(b.begin(),b.end());
 for(auto& u:b){
    Y y;W w=signs(u,y);V t;
    for(int h=0;h<2;h++)for(int d=1;d<=18;d++)
      t.push_back(mod(L(w,h,d)-L(w,h,37-d)));
    a.push_back(t);
 }
 Sys s(transpose(a));vector<S> out;
 for(auto& v:s.nullspace())out.push_back(lin(b,v));
 return out;
}
static Block physical_q(const S& x){
 Y y;W w=signs(x,y);
 int n=0;Block q;
 for(int h=0;h<2;h++)for(int d=1-h;d<=18;d++)q.put(n++,corr(w,h,d));
 for(int j=0;j<3;j++)q.put(n++,y[j+3]+y[j+6]);
 return q;
}
static Block Q(const S& x,int carry){
 if(physical)return physical_q(x);
 Block b;int n=0;
 for(int h=0;h<=1;h++)for(int d=1-h;d<=18;d++){
    int q=0;
    for(int i=0;i<111;i++){
       int j=nxt(i,h,d);
       int u=x[j]-x[i]-carry*(i/37+h>=3);
       q+=R[i]*R[j]*u*u;
    }
    b.put(n++,q);
 }
 for(int t=0;t<3;t++){
    int q=0;
    for(int i=t*37;i<(t+1)*37;i++)q+=R[i]*x[i]*x[i];
    b.put(n++,q);
 }
 need(n==40);return b;
}
struct Target {U linear;Block rhs;W w;Y y;};
static vector<Target> targets;
static int orb[37];
static U inputs;
static void read_data(){
 orb[0]=0;
 for(int j=1,k=0;k<36;k++,j=j*2%37)orb[j]=1+k%6;
 string tag;
 vector<Y> xx;
 vector<vector<Y>> yy;
 while(cin>>tag){
    int i;cin>>i;
    if(tag=="profile"){
        need(i==int(xx.size()));
        Y x;for(int& k:x)cin>>k;xx.push_back(x);
        int n;cin>>n;
        vector<Y> a(n);
        for(auto& y:a)for(int& k:y)cin>>k;
        yy.push_back(a);continue;
    }
    int j=stoi(tag);
    T c;for(int& k:c)cin>>k;

    if(j!=id)continue;
    ++inputs;
    W w=restore(c,xx.at(i));
    U key=1;
    for(int k=0;k<=6;k++){
       int d=k?1<<(k-1):0;
       key|=lane(1+k,mod(-corr(w,4,d)+corr(w,7,d)));
    }
    Block b;int n=0;
    for(int h=0;h<=1;h++)for(int d=1-h;d<=18;d++){
       int q=2+corr(w,h,d);
       for(int i=0;i<111;i++){
           int j=nxt(i,h,d);
           if(abs(R[i]*R[j])!=1)q+=R[i]*R[j]/3;
       }
       b.put(n++,physical?-2-corr(w,h,d):q);
    }
    need(n==37);
    for(auto y:yy[i]){
       U lin=key;
       auto u=b;
       for(int t=0;t<3;t++){
           int base=0;
           for(int j=0;j<37;++j){int a=R[37*t+j];base+=abs(a)==1?a:a/3;}
           lin|=lane(8+t,mod(y[t+3]-y[t+6]));
           u.put(37+t,y[t+3]+y[t+6]-(physical?0:2*base));
       }
       targets.push_back({lin,u,w,y});
    }
 }
 need(inputs>0&&targets.size()>0);
}
static Mat M;static vector<S> B;static int f,guess,z;
static S odd;
static vector<S> forms;
static U reps,linear_ok,affine_trials,after_proj,exact_trials,margins,matches;
static U freq[32];
static bool selftest,found,planted_ok;
static U planted;
static void exact(const Target& t,U label){
    if(selftest){if(label==planted)found=true;return;}
    ++exact_trials;
    auto x=odd;
    for(unsigned i=0;i<forms.size();i++)x=add(x,forms[i],digit(label,i));
    need(!(Q(x,1)-t.rhs));
    Y y;W w=signs(x,y);
    cout<<"congruence";
    for(int a:t.y)cout<<" "<<a;
    cout<<"\n";
    for(auto& z:{t.w,w}){
        for(int i=0;i<333;i++)cout<<((z[i%9]>>(i%37))&1?'-':'+');
        cout<<endl;
    }
    if(t.y!=y)return;
    ++margins;
    for(int h=0;h<=4;h++)for(int d=0;d<=36;d++){
        if(!h&&!d)continue;
        if(corr(w,h,d)+corr(t.w,h,d)!=-2)return;
    }
    ++matches;
    for(auto& v:{t.w,w}){
       cout<<"solution ";
       for(int r=0;r<333;r++)cout<<((v[r%9]>>(r%37))&1?'-':'+');
       cout<<endl;
    }
}
struct Quotient {
 Block rows[40];U lead=0;
 void insert(Block a){
    while(a){
       int h=a.pivot(),v=a.get(h);
       if(!rows[h]){rows[h]=a*v;lead|=1ULL<<h;return;}
       a=a-rows[h]*v;
    }
 }
 Block reduce(Block a)const{
    U m;
    while((m=lead&(a.lo|a.hi))){
       int h=__builtin_ctzll(m);
       a=a-rows[h]*a.get(h);
    }
    return a;
 }
};
// One affine slice per odd part. In the last z variables quotient by all
// columns of homogeneous degree two, solve the resulting linear system,
// then restore every solution and test the original equations.
static Block coeff[24][24],pc[24][24];
static Block evaluate(Block a,Block m[24][24],U label,int n){
 for(int i=0;i<n;i++)if(int k=digit(label,i)){
    Block t{};
    for(int j=0;j<=i;j++)t=t+m[i][j]*digit(label,j);
    a=a+t*k;
 }
 return a;
}
static U nulls[8];static int nf,offset;
static void visit(const Target& t,U a,int left,Block q,const Block* l){
 if(left){
    U v=nulls[left-1];
    visit(t,a,left-1,q,l);
    visit(t,plus3(a,v),left-1,q,l);
    visit(t,plus3(a,negative(v)),left-1,q,l);return;
 }
 ++after_proj;
 for(int i=offset;i<offset+z;i++)if(int d=digit(a,i)){
    Block p=l[i-offset];
    for(int j=offset;j<=i;j++)p=p+coeff[i][j]*digit(a,j);
    q=q+p*d;
 }
 if(!q)exact(t,a);
}
static void test(const Target& t,U a,Block q){
    ++affine_trials;
    Block rows[40]{},linear[8]{};
    U witness[40];
    nf=0;
    for(int i=offset;i<offset+z;i++){
       Block x{};
       for(int j=0;j<offset;j++)x=x+pc[i][j]*digit(a,j);
       U y=lane(i);
       while(x){
          int h=x.pivot(),d=x.get(h);
          if(!rows[h]){rows[h]=x*d;witness[h]=sc(y,d);break;}
          x=x-rows[h]*d;y=plus3(y,sc(witness[h],3-d));
       }
       if(!x)nulls[nf++]=y;
    }
    q=evaluate(q,pc,a,offset);
    while(q){
       int h=q.pivot(),d=q.get(h);
       if(!rows[h])return;
       q=q-rows[h]*d;a=plus3(a,sc(witness[h],3-d));
    }
    q=evaluate(-t.rhs,coeff,a,offset);
    for(int i=offset;i<offset+z;i++)for(int j=0;j<offset;j++)
       linear[i-offset]=linear[i-offset]+coeff[i][j]*digit(a,j);
    visit(t,a,nf,q,linear);
}

static void challenge(const Target& t,const Quotient& proj){
    // Plant a solution of the equations modulo 3. Form its right hand
    // sides from actual signs and correlations, independently of Q.
    // This checks the affine slice, projection and recovery together.
    U a=t.linear;
    for(int i=11;i<11+f;i++)a|=lane(i,1+(i&1));
    S x=odd;
    for(int i=0;i<11+f;i++)x=add(x,forms[i],digit(a,i));
    Target check{};check.linear=t.linear;
    W w=signs(x,check.y);
    int j=0;
    for(int h=0;h<=1;h++)for(int d=1-h;d<=18;++d){
        int b=-corr(w,h,d);
        for(int i=0;i<111;i++){
           int r=R[i]*R[nxt(i,h,d)];
           if(abs(r)>1)b+=r/3;
        }
        check.rhs.put(j++,b);
        int v=mod(corr(w,h+3,d)-corr(w,h+6,d));
        need(v==(h?digit(a,1+orb[d]):0));
        for(int l=0;l<3;l++)need(mod(corr(w,h+3*l,d)-corr(w,h+3*l,37-d))==0);
    }
    for(int k=0;k<3;k++){
        int b=check.y[k+3]+check.y[k+6];
        for(int i=k*37;i<(k+1)*37;i++)b-=2*(abs(R[i])==3?R[i]/3:R[i]);
        check.rhs.put(j++,b);
        need(mod(check.y[k+3]-check.y[k+6])==digit(a,8+k));
    }
    need(j==40&&!(check.rhs-Q(x,1)));
    planted=a;found=false;
    U m=(1ULL<<offset)-1;
    test(check,a&(m|(m<<32)),proj.reduce(-check.rhs));
    need(found);
}

static void slice(){
 Mat a=M;for(int k=0;k<18;k++)a.push_back({});
 for(auto& b:B){
    U u=polar(odd,b,0);
    for(int k=0;k<18;k++)a[k+22].push_back(digit(u,k));
 }
 V bias;
 if(physical){
    bias=probe(odd);Mat columns;
    for(auto& u:B){
       auto v=probe(add(odd,u));
       for(int i=0;i<40;i++)v[i]=mod(v[i]-bias[i]);
       columns.push_back(v);
    }
    a=transpose(columns);
 }
 Sys s(a);
 f=int(s.free.size());need(f<13);++freq[f];
 z=min(7,f);guess=f-z;offset=11+guess;
 forms.clear();
 Mat guard(s.x.size()-s.piv.size());
 U p=polar(odd,S{},1);
 for(int i=0;i<11;i++){
    V b;
    for(int d=0;d<=18;d++)
       b.push_back(i==0?mod(-moment(S{},1,d,true)):int(i==1+orb[d]));
    for(int t=0;t<3;t++)b.push_back(i==8+t);
    for(int k=0;k<18;k++)b.push_back(i==0?mod(-digit(p,k)):0);
    if(physical&&!i)for(int j=0;j<40;j++)b[j]=mod(-bias[j]);
    V c(B.size());
    for(unsigned j=0;j<s.x.size();j++){
        int u=mod(inner_product(s.trans[j].begin(),s.trans[j].end(),b.begin(),0));
        if(j<s.piv.size())c[s.piv[j]]=u;
        else guard[j-s.piv.size()].push_back(u);
    }
    forms.push_back(lin(B,c));
 }
 for(auto& c:s.nullspace())forms.push_back(lin(B,c));
 if(physical)for(int i=11;i+1<11+f;i++)forms[i]=add(forms[i],forms[i+1],2);
 vector<U> conditions;for(auto& r:guard)conditions.push_back(pack(r));
 // Slot zero is the constant one. All entries are lower triangular.
 S c=add(odd,forms[0]);
 Block q=Q(c,1);
 coeff[0][0]=q;
 for(int i=1;i<11+f;i++){
    auto a=Q(add(c,forms[i]),1)-q,b=Q(add(c,forms[i],2),1)-q;
    coeff[i][0]=b-a;
    coeff[i][i]=-(a+b);
    for(int j=1;j<i;j++)
       coeff[i][j]=Q(add(add(c,forms[i]),forms[j]),1)-q-a-coeff[j][0]-coeff[j][j];
 }
 Quotient proj;
 for(int i=offset;i<11+f;i++)for(int j=offset;j<=i;j++)
    proj.insert(coeff[i][j]);
 for(int i=0;i<11+f;i++)for(int j=0;j<=i;j++)pc[i][j]=proj.reduce(coeff[i][j]);
 for(auto& t:targets){
    bool ok=true;
    for(auto u:conditions){
        unsigned x=unsigned(t.linear|(t.linear>>32)),y=unsigned(u|(u>>32));
        int d=2*__builtin_popcount(x&y)-__builtin_popcountll(u&t.linear);
        if(d%3){ok=false;break;}
    }
    if(!ok)continue;
    if(selftest){challenge(t,proj);planted_ok=true;return;}
    ++linear_ok;
    auto rhs=proj.reduce(-t.rhs);
    for(int k=0;k<pow3[guess];k++){
       U a=t.linear;
       for(int j=11,r=k;r;r/=3,j++)a|=lane(j,r%3);
       test(t,a,rhs);
    }
 }
}
int main(int argc,char**argv){
 selftest=(argc==3&&string(argv[2])=="--plant");
 physical=(argc==3&&string(argv[2])=="--physical");
 need(argc==2||selftest||physical);init(atoi(argv[1]));read_data();
 B=basis(false);Mat columns;
 if(physical)reverse(B.begin(),B.end());
 for(auto& b:B)columns.push_back(moments(b,false));
 M=transpose(columns);
 auto O=physical?odd_kernel():ker(true);int d=int(O.size());
 cout<<"size "<<id<<" "<<d<<" "<<inputs<<" "<<targets.size()<<endl;
 for(int v=1;v<pow3[d];v++){
    odd={};
    for(int j=0,t=v;t;t/=3,j++)odd=add(odd,O[j],t%3);
    if(!canonical(odd))continue;
    ++reps;slice();
    if(planted_ok){cout<<"planted "<<id<<" "<<f<<endl;return 0;}
 }
 need(!selftest);
 cout<<"totals "<<id<<" "<<reps<<" "<<linear_ok<<" "<<affine_trials<<" "<<after_proj<<" "<<exact_trials<<" "<<margins<<" "<<matches<<endl;
 cout<<"ranks";for(int i=0;i<=11;i++)cout<<" "<<freq[i];cout<<endl;
}
