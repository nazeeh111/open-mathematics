// Necessary change patterns for the centered invariant y case.
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <iostream>
#include <map>
#include <fstream>
#include <string>
#include <utility>
using namespace std;
using U=uint64_t;
using I=unsigned;
static int exp3[13],idx[37],pow2[36];
struct Bits {I a=0,b=0;};
static inline Bits add(Bits x,Bits y){
    I free=~(x.a|x.b),n=~(y.a|y.b);
    return {(x.a&n)|(free&y.a)|(x.b&y.b),(x.b&n)|(free&y.b)|(x.a&y.a)};
}
static inline Bits opp(Bits x){return {x.b,x.a};}
static inline int value(Bits v){
    I a=v.a,b=v.b;int t=0;
    while(a){t+=exp3[__builtin_ctz(a)];a&=a-1;}
    while(b){t+=2*exp3[__builtin_ctz(b)];b&=b-1;}
    return t;
}
static void need(bool b){if(!b){cerr<<"bad computation\n";exit(2);}}
static int matrix[9][3]={{0,0,0},{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0},{1,1,1},{2,2,2}};

namespace margins {
static int rotation(int mask,int i){
    return ((mask>>i)|(mask<<(12-i)))&4095;
}
static void init(){
    exp3[0]=1;for(int i=0;i<12;i++)exp3[i+1]=3*exp3[i];
    idx[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37){idx[j]=i%12;pow2[i]=j;}
}
static Bits w[12][9][12];

static void fields(){
    for(int r=0;r<12;r++)for(int k=1;k<9;k++){
        int x[37]={};
        for(int j=0;j<3;j++)x[pow2[r+12*j]]=matrix[k][j];
        for(int i=0;i<12;i++){
            Bits v;
            for(int d=1;d<=18;d++){
                int u=90;
                for(int h=i;h<36;h+=12)u+=x[(pow2[h]+d)%37]-x[(pow2[h]+37-d)%37];
                if(u%3==1)v.a|=1u<<(d-1);
                if(u%3==2)v.b|=1u<<(d-1);
            }
            w[r][k][i]=v;
        }
    }
}
static int supp,weight,twos,order1[12];
static U stats[9][16],admissible[9][12],sum[10][10];
static Bits kernel[12];
static vector<I> allowed;
static inline bool check(int mask){
    if(twos&mask)return false;
    // y(0) is one modulo 3. A changing orbit costs 7 or 9 per column.
    return 1+27*weight+3*__builtin_popcount(mask)-9*__builtin_popcount(mask&supp)<=166;
}
static void search(int i,Bits x){
    if(i==0){
        if(check(4095^x.b))allowed.push_back(value(x));
        return;
    }
    search(i-1,x);search(i-1,add(x,kernel[i-1]));search(i-1,add(x,opp(kernel[i-1])));
}
static void examine(U code,Bits* a){
    Bits basis[18]{},rows[18]{};
    int d=0;
    for(int i=0;i<12;i++){
        Bits x=a[i],t{1u<<i,0};
        while(x.a|x.b){
            int q=__builtin_ctz(x.a|x.b);
            if(!basis[q].a){
                if(x.b>>q&1)t=opp(t),x=opp(x);
                basis[q]=x;rows[q]=t;break;
            }
            if((x.a>>q)&1)x=add(x,opp(basis[q])),t=add(t,opp(rows[q]));
            else x=add(x,basis[q]),t=add(t,rows[q]);
        }
        if(!(x.a|x.b))kernel[d++]=t;
    }
    stats[weight][d]++;
    if(!d)return;
    allowed.clear();
    search(d,{});
    if(allowed.empty())return;
    bool u=allowed.size()==1&&allowed[0]==0;
    int j=__builtin_popcount(twos);
    sum[weight][j]++;
    admissible[weight][u]++;
    admissible[weight][2+u]+=allowed.size();
    {
        cout<<code<<" "<<allowed.size();
        for(int k:allowed)cout<<" "<<k;
        cout<<"\n";
    }
}
static void gen(int i,int cost,int state,U code,Bits* x){
    if(cost>167)return;
    if(i==weight){examine(code,x);return;}
    int j=order1[i];
    Bits a[12];
    for(int k=1;k<=8;k++){
        bool constant=k>=7;
        if(constant&&!state&&k==8)continue;
        if(!constant&&state!=2&&(state==0?k!=1:k>2))continue;
        // With a preceding constant, the sign has already been chosen.
        // A cyclic shift still puts a zero in the first position.
        for(int l=0;l<12;l++)a[l]=add(x[l],w[j][k][l]);
        if(constant)twos|=1<<j;
        gen(i+1,cost+(constant?27:21),constant?max(state,1):2,code|(U(k)<<(4*j)),a);
        if(constant)twos^=1<<j;
    }
}
static void run(int k){
    weight=k;
    for(supp=1;supp<4096;supp++)if(__builtin_popcount(supp)==weight){
        bool least=true;
        for(int j=1;j<12;j++)if(rotation(supp,j)<supp)least=false;
        if(!least)continue;
        int i=0;
        for(int j=0;j<12;j++)if((supp>>j)&1)order1[i++]=j;
        Bits x[12]{};
        gen(0,0,0,0,x);
    }
    cerr<<"level "<<k<<" dimensions";
    for(auto u:stats[k])cerr<<" "<<u;
    cerr<<" live";for(auto u:admissible[k])cerr<<" "<<u;
    cerr<<" selected";for(auto u:sum[k])cerr<<" "<<u;
    cerr<<endl;
}
}

namespace ternary {
static Bits sys[12][9][13];
static void init(){
    exp3[0]=1;for(int i=0;i<12;i++)exp3[i+1]=3*exp3[i];
    idx[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37){idx[j]=i%12;pow2[i]=j;}
    for(int i=0;i<12;i++)for(int z=1;z<9;z++){
        int e[37]={};
        for(int j=0;j<3;j++)e[pow2[i+12*j]]=matrix[z][j];
        for(int k=0;k<=12;k++){
            Bits u;
            for(int j=0;j<=18;j++){
                int t=0;for(int h=0;h<37;h++)if(idx[h]==k)
                    t+=e[(h+j)%37]+e[(h+37-j)%37];
                if(t%3==1)u.a|=1<<j;
                if(t%3==2)u.b|=1<<j;
            }
            sys[i][z][k]=u;
        }
    }
}
static U counts[14];
static int dig[12],places[12],q,r;
static Bits whole[13];
struct Basis{
    Bits a[19]{},b[19]{},ker[20]{};
    int d=0;
    void insert(Bits x,Bits track){
        while(x.a|x.b){
            int i=__builtin_ctz(x.a|x.b);
            if(!a[i].a){
                if(x.b>>i&1)x=opp(x),track=opp(track);
                a[i]=x;b[i]=track;return;
            }
            if(x.a>>i&1)x=add(x,opp(a[i])),track=add(track,opp(b[i]));
            else x=add(x,a[i]),track=add(track,b[i]);
        }
        if(track.a|track.b)ker[d++]=track;
    }
};
static I chosen[531441],stmp=0;
static vector<int> offers;
static int nvar;
static void enum0(const Basis& b,int d,Bits v){
    if(!d){
        int n=value(v);
        if(!r&&n==0)return;
        if((v.a|v.b)>>unsigned(q-1)!=unsigned((1<<r)-1))return;
        if(chosen[n]!=stmp){
            chosen[n]=stmp;offers.push_back(n);
        }
        return;
    }
    auto t=b.ker[d-1];
    enum0(b,d-1,v);enum0(b,d-1,add(v,t));enum0(b,d-1,add(v,opp(t)));
}
static Bits mult(Bits x,int u){return u==0?Bits{}:(u==1?x:opp(x));}
static void test(U code,int n){
    ++counts[0];counts[1]+=n;
    ++stmp;
    q=r=0;
    for(int i=0;i<13;i++)whole[i]={};
    for(int i=0;i<12;i++){
        int c=dig[i]=code>>(4*i)&15;
        if(c==0)continue;
        places[q++]=i;r+=c>=7;
        for(int l=0;l<13;l++)whole[l]=add(whole[l],sys[i][c][l]);
    }
    nvar=q-1+r;
    need(nvar<=12);
    Basis fixed;
    for(int i=0;i<13;i++)if(i==12||!dig[i])fixed.insert(whole[i],{});
    offers.clear();
    for(int h=0;h<n;h++){
        int x;need(bool(cin>>x));
        int m[13]={};
        for(int i=0;i<12;i++)m[i]=x/exp3[i]%3;
        // m here is the offset m-1. In sums against h_i or e_i, the
        // constant 1 disappears because their orbit sums are zero.
        Basis b=fixed;
        int t=q-1;
        for(int j=0;j<q;j++){
            int i=places[j];
            auto at=[&](int z){
                Bits v;
                for(int l=0;l<12;l++)v=add(v,mult(sys[i][z][l],m[l]));
                return v;
            };
            if(j!=0){
                auto v=add(at(dig[i]),opp(mult(whole[i],(m[i]+1)%3)));
                b.insert(v,{1u<<(j-1),0});
            }
            if(dig[i]>=7){
                need(m[i]==2);
                b.insert(at(1),{1u<<t,0});++t;
            }
        }
        need(t==nvar);
        if(b.d){
            ++counts[2];counts[3]+=exp3[b.d];
            enum0(b,b.d,{});
        }
    }
    if(!offers.empty()){
        ++counts[4];counts[5]+=offers.size();
        cout<<code<<" "<<offers.size();
        for(int i:offers)cout<<" "<<i;
        cout<<"\n";
    }
}
}

namespace terminal {
using V=array<int,111>;
static constexpr int p=1009;
static int mod(int n){n%=p;return n<0?n+p:n;}
static int rem(int n){int v=mod(n);return v>p/2?v-p:v;}
static int pow3(int n){int u=n%3;return u>1?u-3:(u< -1?u+3:u);}
static int ctr(int j,int k){return (37*j+75*k)%111;}
static int inv[10008],orb[13][3],size0[13];
static void init(){
    exp3[0]=1;for(int i=0;i<12;i++)exp3[i+1]=3*exp3[i];
    idx[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37){idx[j]=i%12;pow2[i]=j;}
    for(int i=0;i<13;i++){
        size0[i]=i==12?1:3;
        for(int h=0;h<size0[i];h++){
            int j=i==12?0:pow2[i];
            for(int r=0;r<h;r++)j=26*j%37;
            orb[i][h]=j;
        }
    }
    inv[1]=1;for(int i=2;i<p;i++)inv[i]=mod(-inv[p%i]*(p/i));
    for(int i=1;i<p;i++)need(mod(i*inv[i])==1);
}
static U cnt[12];
static int x[36][28],sol[27];
static int nvar;
static V row,d;
static int wh[26],pos[26],flags[26];
static void prepare(U code,int enc){
    row={};d={};nvar=0;
    int mass=0;
    for(int i=0;i<12;i++)mass+=((code>>(4*i))&15)>0;
    int u=0,v=mass-1;
    auto addvar=[](int i,int j,int z){
        wh[nvar]=i;pos[nvar]=j;flags[nvar]=z;++nvar;
    };
    for(int i=0;i<13;i++){
        int z=(code>>(4*i))&15;
        if(!z){
            addvar(i,0,0);addvar(i,1,0);continue;
        }
        int q=u?enc/exp3[u-1]%3:0;u++;
        int e=z<=6?0:(enc/exp3[v++]%3);
        need(z<=6||e);
        for(int j=0;j<3;j++){
            int t=matrix[z][j],b=q*t+e*j;
            int r=orb[i][j];
            d[ctr(0,r)]=pow3(b);
            d[ctr(1,r)]=pow3(b-t);
            d[ctr(2,r)]=pow3(b+t);
            need(d[ctr(0,r)]+d[ctr(1,r)]+d[ctr(2,r)]==0);
        }
        for(int t=0;t<3;t++){
            int b=0,r=0;
            for(int h=0;h<3;h++)if(d[ctr(t,orb[i][h])])b=-3*d[ctr(t,orb[i][h])],r=h;
            if(!b){need(z<=6&&t==q);addvar(i,t,1);continue;}
            for(int j=0;j<3;j++){
                int k=ctr(t,orb[i][(r+j)%3]);
                need(abs(b)==3);row[k]=b;b+=6*d[k];
            }
            need(b==row[ctr(t,orb[i][r])]);
        }
    }
    need(nvar<=24);
}
static void test(U code,int enc){
    ++cnt[0];prepare(code,enc);
    const int n=nvar;
    for(int h=1;h<=36;h++){
        int j=ctr(1,h);int v=0;
        V gain;
        for(int u=0;u<111;u++){
            int r=(u+j)%111;
            gain[u]=d[r]+d[(u+111-j)%111];
            v-=row[u]*gain[u]+6*d[u]*d[r];
        }
        x[h-1][n]=mod(v);
        for(int i=0;i<n;i++){
            int c=0;
            for(int k=0;k<size0[wh[i]];k++)c+=gain[ctr(pos[i],orb[wh[i]][k])];
            x[h-1][i]=mod(c);
        }
    }
    int m=0;
    for(int k=0;k<n;k++){
        int i=m;while(i<36&&!x[i][k])i++;
        if(i==36)continue;
        if(i!=m)swap(x[i],x[m]);
        int iv=inv[x[m][k]];
        for(int j=k;j<=n;j++)x[m][j]=mod(x[m][j]*iv);
        for(int t=m+1;t<36;t++)if(x[t][k]){
            int a=x[t][k];
            for(int j=k;j<=n;j++)x[t][j]=mod(x[t][j]-a*x[m][j]);
        }
        m++;
    }
    for(int i=m;i<36;i++)if(x[i][n])return;
    ++cnt[1];
    need(m==n);
    for(int i=n-1;i>=0;i--){
        int a=x[i][n];for(int j=i+1;j<n;j++)a-=x[i][j]*sol[j];
        int t=sol[i]=rem(a);
        if(flags[i]){
            if(t%2==0||abs(t)>3)return;
        }else if(t%2!=0||abs(t)>6)return;
    }
    ++cnt[2];
    for(int i=0;i<n;i++)for(int j=0;j<size0[wh[i]];j++)row[ctr(pos[i],orb[wh[i]][j])]=sol[i];
    for(int j=1;j<=36;j++){
        int a=0,h=ctr(1,j);
        for(int u=0;u<111;u++){
            int r=(u+h)%111;
            a+=row[u]*d[r]+d[u]*row[r]+6*d[u]*d[r];
        }
        if(a)return;
    }
    ++cnt[3];
    for(int j=0;j<37;j++){
        int a=row[ctr(0,j)],b=row[ctr(1,j)],c=row[ctr(2,j)];
        if(max(a,max(b,c))-min(a,min(b,c))>6)return;
    }
    ++cnt[4];
    cout<<"survive "<<code<<" "<<enc;for(int v:row)cout<<" "<<v;cout<<"\n";
}
}

int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    need(argc>=2);
    string mode=argv[1];
    if(mode=="margins"){
        need(argc==3);
        int k=atoi(argv[2]);need(1<=k&&k<=7);
        margins::init();margins::fields();margins::run(k);
        return 0;
    }
    if(mode=="ternary"){
        ternary::init();
        U code;int n;
        while(cin>>code>>n)ternary::test(code,n);
        need(cin.eof());
        cerr<<"counts";for(int i=0;i<6;i++)cerr<<" "<<ternary::counts[i];cerr<<endl;
        return 0;
    }
    need(mode=="terminal");
    terminal::init();
    U code;int n;
    while(cin>>code>>n)for(int j=0;j<n;j++){
        int v;need(bool(cin>>v));
        terminal::test(code,v);
    }
    need(cin.eof());
    cerr<<"cases";for(int i=0;i<5;i++)cerr<<" "<<terminal::cnt[i];cerr<<endl;
}
