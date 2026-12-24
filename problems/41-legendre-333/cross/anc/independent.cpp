// Independent enumeration by multiplying integer polynomials, without the parity sieve.
#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <algorithm>
using namespace std;
using A = array<int,6>;
using L = int64_t;
static void require(bool ok){ if(!ok)abort(); }
constexpr int p=167;

static A power(const A& v,int eps){
    // Store the six-term seed and all of its conjugates as nine-term words.
    int c[37][9]{};
    int s=1,t=1;
    for(int i=0;i<36;i++,s=2*s%333,t*=eps)
        for(int k=0;k<6;k++)c[s%37][k*s%9]=t*v[k];
    // Difference of the constant and linear coefficients in Y of W times W*.
    int poly[9]{};
    for(int j=1;j<37;j++)for(int k=0;k<9;k++)for(int m=0;m<9;m++)
        poly[(k+9-m)%9]+=c[j][m]*(c[j][k]-c[(j+1)%37][k]);
    A z{};
    for(int i=0;i<6;i++)z[i]=poly[i]-poly[6+i%3];
    return z;
}

static void checkScalar(int eps){
    A q[6][6]{};
    for(int i=0;i<6;i++){
        A x{};x[i]=1;
        q[i][i]=power(x,eps);
    }
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){
        A x{};x[i]=x[j]=1;
        q[i][j]=power(x,eps);
        for(int s=0;s<6;s++)q[i][j][s]-=q[i][i][s]+q[j][j][s];
    }
    auto eval=[&](const A& v,int s){
        L z=0;
        for(int i=0;i<6;i++)for(int j=0;j<=i;j++)z+=L(q[i][j][s])*v[i]*v[j];
        return z;
    };
    auto block=[&](int i,int j,int a,int b){
        return q[i][i][0]*a*a+q[j][j][0]*b*b+q[j][i][0]*a*b;
    };
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)if((i-j)%3)require(!q[i][j][0]);
    constexpr int e=p*p;
    vector<vector<array<int,2>>> list(e+1);
    for(int x=-32;x<=32;x++)for(int y=-32;y<=32;y++){
        int k=block(1,4,x,y);
        require(k==37*(x*x-x*y+y*y)&&k==block(2,5,x,y));
        if(k<=e)list[k].push_back({x,y});
    }
    L tested=0,reduced=0,one=0,survivors=0;
    for(int x=-334;x<=334;x++)for(int y=-334;y<=334;y++){
        int g=block(0,3,x,y);
        require(g>=x*x-x*y+y*y);
        if(g>e||(e-g)%37)continue;
        for(int j=0;j<=e-g;j+=37)for(auto b:list[j])for(auto c:list[e-g-j]){
            A v{x,b[0],c[0],y,b[1],c[1]};
            tested++;
            require(eval(v,0)==e);
            if((x%2)&&!((y|v[1]|v[2]|v[4]|v[5])&1))reduced++;
            if(eval(v,1))continue;
            one++;
            A t=power(v,eps);
            for(int k=0;k<6;k++)require(t[k]==eval(v,k));
            if(!all_of(t.begin()+1,t.end(),[](int z){return z==0;}))continue;
            require(eps==1&&abs(x)==p&&g==e&&y==0);
            survivors++;
        }
    }
    cout<<"Integer norm "<<eps<<" "<<tested<<" "<<reduced<<" "<<one<<" "<<survivors<<endl;
    require(tested==(eps==1?2605514:2565408)&&reduced==(eps==1?97298:82656));
    require(one==(eps==1?270:172)&&survivors==(eps==1?2:0));
}

// Evaluate directly in (Z/q^2)[T]/(T^2-uT+1).
constexpr L prime=427423, mod=prime*prime;
static L mul(L a,L b){return L((__int128(a)*b)%mod);}
static L binary(L x,L k){
    L v=1;
    for(;k;k/=2,x=mul(x,x))if(k&1)v=mul(v,x);
    return v;
}
static array<L,2> next37(L u){
    L x=1,y=0;
    for(int i=0;i<37;i++){
        L t=(x+mul(y,u))%mod;
        x=(mod-y)%mod;y=t;
    }
    return {x,y};
}
static void checkPrime(){
    for(L i=2;i*i<=prime;i++)require(prime%i!=0);
    L a=mul(mod-172,binary(81,prime*(prime-1)-1))%prime;
    require((81*a+172)%prime==0);
    require(binary((mod+mul(a,a)-4)%mod,(prime-1)/2)%prime==prime-1);
    for(L u=a;u<mod;u+=prime){
        if(next37(u)==array<L,2>{1,0}){
            L val=(172+81*u)%mod;
            require(val&&val%prime==0);
            cout<<"Quadratic lift "<<u<<" residue "<<val<<endl;
            return;
        }
    }
    abort();
}
int main(){
    checkScalar(1);checkScalar(-1);
    checkPrime();
}
