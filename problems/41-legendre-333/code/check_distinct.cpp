// Independent verifier for the sign stage of the different order-three actions.
// Work at natural cyclic indices. Interpolate the four-term quadratic test
// from correlations of actual sign rows. No projection search code is used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=vector<int>;
using M=vector<I>;
using Row=array<int,333>;
using U=uint64_t;
static void insist(bool a){if(!a){cerr<<"cyclic checker failed\n";exit(2);}}
static int red(int x){return (x%3+3)%3;}
static U pow3(int h){U n=1;while(h-->0)n*=3;return n;}
static I digits(U id,int n){
    I b(n);for(int& v:b){v=id%3;id/=3;}insist(id==0);return b;
}
static int corr(const Row& x,int s){
    int y=0;
    for(int i=0;i<333;++i)y+=x[i]*x[(i+s)%333];
    return y;
}
static I z,which,shift,lags,goal;
static int size0,unit;
static bool plant;
static Row signs(const I& beta){
    Row b;
    for(int i=0;i<111;i++){
        int k=red(shift[i]+(which[i]<0?0:beta[which[i]]));
        for(int j=0;j<3;j++)
            b[i+111*j]=abs(z[i])==3?z[i]/3:(k==j?-z[i]:z[i]);
    }
    return b;
}
static void setup(const string& s,int g){
    insist(s.size()==111);
    unit=10+111*g;
    z.clear();lags.clear();goal.assign(333,0);
    for(char c:s){insist('0'<=c&&c<='3');z.push_back(2*(c-'0')-3);}
    int fixed=-1;
    for(int i=0;i<111;i++){
        if(i%3==1){
            if(i<=i*10%111&&i<=i*100%111&&i%37)lags.push_back(i);
            int a=0;
            for(int j=0;j<111;j++)a+=z[j]*z[(j+i)%111];
            insist(a%3==0);
            for(int j=0;j<3;j++)goal[i+111*j]=a/3;
        }
        if(i%3&&abs(z[i])==1)fixed=i;
    }
    insist(fixed>0&&lags.size()==12);
    // The other program uses the first moving mixed orbit in exponent order.
    // Instead fix the last moving mixed position in natural order.
    which.assign(111,-2);shift.assign(111,0);size0=0;
    auto setorbit=[&](int i,int var){
        int a=i;
        do {
            insist(z[a%111]==z[i]&&which[a%111]==-2);
            which[a%111]=var;
            shift[a%111]=a/111;
            a=a*unit%333;
        }while(a!=i);
    };
    insist(z[0]==1);
    setorbit(0,-1);setorbit(fixed,-1);
    for(int i=0;i<111;i++)if(abs(z[i])==1&&which[i]==-2)setorbit(i,size0++);
    if(plant){
        I values(size0);for(int i=0;i<size0;i++)values[i]=(i*i+2)%3;
        auto x=signs(values);
        for(int i=1;i<333;i+=3)goal[i]=corr(x,i);
    }
}
// C(s+111) - C(s) is affine modulo 3, since each mixed/mixed
// contribution has the same quadratic part at all three lifts.
static I delta(const I& u){
    auto x=signs(u);
    I d;for(int s:lags)d.push_back(red(corr(x,s+111)-corr(x,s)-goal[s+111]+goal[s]));
    return d;
}
static I origin;
static M directions;
static bool linear(){
    I u(size0);
    I b=delta(u);
    M A(12,I(size0+1));
    for(int i=0;i<12;i++)A[i][size0]=red(-b[i]);
    for(int j=0;j<size0;j++){
        u[j]=1;I v=delta(u);u[j]=0;
        for(int i=0;i<12;i++)A[i][j]=red(v[i]-b[i]);
    }
    // Eliminate from right to left. Construct free directions by substitution.
    I pivot,freecols;
    for(int j=size0-1;j>=0;j--){
        int rank=int(pivot.size()),i=rank;
        while(i<12&&!A[i][j])i++;
        if(i==12){freecols.push_back(j);continue;}
        swap(A[i],A[rank]);pivot.push_back(j);
        int inv=A[rank][j];for(int& a:A[rank])a=red(inv*a);
        for(int k=rank+1;k<12;k++){
            int h=A[k][j];
            for(int t=0;t<=size0;t++)A[k][t]=red(A[k][t]-h*A[rank][t]);
        }
    }
    auto solve=[&](int free){
        I out(size0);
        if(free>=0)out[free]=1;
        for(int i=int(pivot.size())-1;i>=0;i--){
            int v=free<0?A[i][size0]:0;
            for(int j=0;j<pivot[i];j++)v-=out[j]*A[i][j];
            out[pivot[i]]=red(v);
        }
        return out;
    };
    origin=solve(-1);directions.clear();
    for(int j:freecols)directions.push_back(solve(j));
    for(int i=int(pivot.size());i<12;i++)if(A[i][size0])return false;
    return true;
}
static Row expand(const I& u){
    I v=origin;
    for(int i=0;i<int(u.size());i++)if(u[i])
        for(int j=0;j<size0;j++)v[j]+=u[i]*directions[i][j];
    return signs(v);
}
static I at(const I& u){
    auto x=expand(u);
    I v;
    for(int s:lags){
        int a=red(corr(x,s)-goal[s]);
        insist(a==red(corr(x,s+111)-goal[s+111]));
        v.push_back(a);
    }
    return v;
}
struct Q {
    int c=0;
    I l;
    M m;
    int eval(const I& t,int off=0)const{
        int a=0;
        for(int i=0;i<int(t.size());i++){
            int b=l[off+i];
            for(int j=0;j<=i;j++)b+=t[j]*m[off+i][off+j];
            a+=b*t[i];
        }
        return a;
    }
};
static vector<Q> interpolate(int n){
    I a(n),c=at(a);M first(n);
    vector<Q> polys;
    for(int i:c)polys.push_back({i,I(n),M(n,I(n))});
    for(int i=0;i<n;i++){
        a[i]=1;first[i]=at(a);a[i]=2;auto b=at(a);a[i]=0;
        for(int k=0;k<12;k++){
            auto& q=polys[k];
            q.l[i]=red(b[k]-first[i][k]);
            q.m[i][i]=red(first[i][k]-c[k]-q.l[i]);
        }
        for(int j=0;j<i;j++){
            a[i]=a[j]=1;auto t=at(a);a[i]=a[j]=0;
            for(int k=0;k<12;k++)
                polys[k].m[i][j]=red(t[k]-first[i][k]-first[j][k]+c[k]);
        }
    }
    return polys;
}
using Bits=bitset<81>;
static U candidates,exact;
static void confirm(const I& u){
    for(int a:at(u))insist(!a);
    ++candidates;
    auto x=expand(u);
    for(int i=0;i<333;i++)insist(x[i]==x[i*unit%333]);
    for(int s=1;s<333;s+=3)if(corr(x,s)!=goal[s])return;
    ++exact;
}
static void test(int n){
    insist(n<=21);
    auto polys=interpolate(n);
    int tail=min(n,4),prefix=n-tail,states=int(pow3(tail));
    I a;
    M y;
    for(int i=0;i<states;i++)y.push_back(digits(i,tail));
    // Given the prefix, only the linear and constant terms on the
    // final four variables change. Tabulate all 3^5 possibilities.
    vector<vector<Bits>> table(12,vector<Bits>(3*states));
    for(int k=0;k<12;k++)for(int b=0;b<states;b++){
        int h=polys[k].eval(y[b],prefix);
        for(int l=0;l<states;l++){
            int c=h;
            for(int j=0;j<tail;j++)c+=y[l][j]*y[b][j];
            table[k][l*3+red(-c)].set(b);
        }
    }
    for(U id=0;id<pow3(prefix);id++){
        a=digits(id,prefix);
        Bits possible;possible.set();
        for(int k=0;k<12;k++){
            auto& q=polys[k];
            int code=0;
            for(int i=n-1;i>=prefix;i--){
                int r=0;for(int j=0;j<prefix;j++)r+=q.m[i][j]*a[j];
                code=code*3+red(r);
            }
            possible&=table[k][code*3+red(q.c+q.eval(a))];
            if(possible.none())break;
        }
        if(possible.any())for(int j=0;j<states;j++)if(possible[j]){
            I v=a;v.insert(v.end(),y[j].begin(),y[j].end());confirm(v);
        }
    }
}
int main(int argc,char**argv){
    plant=argc==2&&string(argv[1])=="--plant";
    insist(plant||argc==1);
    string s;
    while(cin>>s)for(int g=0;g<3;g++){
        setup(s,g);
        bool ok=linear();
        int n=int(directions.size());
        candidates=exact=0;
        if(ok)test(n);
        if(plant)insist(exact>0);
        cout<<s<<" "<<g<<" "<<size0<<" "<<n<<" "<<ok<<" "<<(ok?pow3(n):0)
            <<" "<<candidates<<" "<<exact<<"\n";
    }
}
