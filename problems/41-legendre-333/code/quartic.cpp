// List all length-111 candidates over the six quartic margins.
// h and g, totals, central triple, attainable #threes in the partner,
// and the ten orbit entries specify one independent search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
struct Option {
    T val;
    int x[9],y[9],a,b,m;
};
static void need(bool a){if(!a){cerr<<"quartic check failed\n";exit(2);}}
static int mod37[37],cs[18],rep[9];
static int x[10],kind,g;
static T S,c;
static U ok,counts[5];
static vector<Option> ops[9];
static U dp[10][63][63];
static int X[10][9],Y[10][9];
static T row[9];
static int wt(T t){
    int k=0;for(int a:t)k+=abs(a)==3;
    return k;
}
static void prepare(){
    int r,a[333];need(bool(cin>>r)&&r==25846028);
    for(int& t:a)need(bool(cin>>t)&&abs(t)<=1000000);
    for(int j=0,v=1;j<36;j++,v=2*v%37){
        mod37[v]=j%18;
        if(j<9)rep[j]=v;
        cs[j%18]+=a[v*9];
    }
    need(bool(cin>>kind>>g));
    for(int& t:S)need(bool(cin>>t));
    for(int& t:c)need(bool(cin>>t));
    need(bool(cin>>ok));
    for(int& t:x)need(bool(cin>>t));
    need(c[0]+c[1]+c[2]==x[0]&&(g==0||c[1]==c[2]));
    for(int i=0;i<9;i++){
        for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2){
            int d=x[i+1]-a-b;
            if(abs(d)>3)continue;
            Option h{};
            h.val={a,b,d};h.a=a;h.b=g?0:b;h.m=wt(h.val);
            for(int j=0;j<9;j++){
                int u=cs[i+j],v=cs[(i+j+9)%18];
                h.x[j]=(2*a-b-d)*(u+v);
                h.y[j]=(b-d)*(u+(g?-v:v));
            }
            ops[i].push_back(h);
        }
        X[0][i]=(2*c[0]-c[1]-c[2])*1000000;
        Y[0][i]=(c[1]-c[2])*1000000;
    }
    dp[9][31][31]=1;
    for(int i=8;i>=0;i--){
        for(int a=4;a<=58;a++)for(int b=4;b<=58;b++)if(dp[i+1][a][b])
            for(auto &h:ops[i])dp[i][a+h.a][b+h.b]|=dp[i+1][a][b]<<h.m;
    }
}
static void report(){
    // The list contains T, not an approximation to it.
    T A[37];A[0]=c;
    for(int j=1;j<37;j++){
        int k=mod37[j];A[j]=row[k%9];
        if(g&&k>=9)swap(A[j][1],A[j][2]);
    }
    int x[37],y[37];
    for(int j=0;j<37;j++){
        x[j]=(A[j][0]-A[j][2])/2;
        y[j]=(A[j][1]-A[j][2])/2;
    }
    auto coeff=[&](int d){
        int u=d?0:167;
        for(int j=0;j<37;j++){
            int k=(j+d)%37;
            u-=x[j]*x[k]+y[j]*y[k]-x[j]*y[k];
        }
        return u;
    };
    int m=coeff(0),s=m;
    cout<<m;
    for(int j:rep){
        int t=coeff(j);
        s+=4*t;cout<<" "<<t;
    }
    need(s==167-(3*(S[0]*S[0]+S[1]*S[1]+S[2]*S[2])-1)/8);
    cout<<" ";
    for(auto v:row)for(int a:v)cout<<char('0'+(a+3)/2);
    cout<<"\n";
}
static void visit(int i,int a,int b,U needWt,int ord){
    if(i==9){
        ++counts[0];
        if(ord>0)return;
        ++counts[1];
        for(int j=0;j<9;j++){
            int64_t f=X[9][j],v=Y[9][j];
            if(f*f+3*v*v>51693000LL*51693000)return;
        }
        ++counts[2];
        report();return;
    }
    for(const Option& h:ops[i]){
        int r=a-h.a,t=b-h.b;
        U pass=(needWt>>h.m)&dp[i+1][r][t];
        if(!pass)continue;
        row[i]=h.val;
        int cmp=(g&&!ord)?h.val[1]-h.val[2]:ord;
        if(cmp<=0)for(int j=0;j<9;j++){
            X[i+1][j]=X[i][j]+h.x[j];
            Y[i+1][j]=Y[i][j]+h.y[j];
        }
        visit(i+1,r,t,pass,cmp);
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    prepare();
    int a=31+(S[0]-c[0])/4,b=31+(g?0:(S[1]-c[1])/4);
    U allowed=0;
    for(int k=0;k<=27;k++){
        int w=55-wt(c)-4*k;
        if(w>=0&&((ok>>w)&1))allowed|=U(1)<<k;
    }
    visit(0,a,b,allowed&dp[0][a][b],0);
    cerr<<"done "<<kind<<" "<<g;
    for(int j=0;j<3;j++)cerr<<" "<<counts[j];
    cerr<<"\n";
}
