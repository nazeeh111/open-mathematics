// Independent enumeration of candidate frames by indexing all signed slot
// assignments by their two target coordinates. The pair products here are
// computed in the cyclic ring of length nine, with no Eisenstein arithmetic.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using A=array<int,3>;
using Word=array<int,12>;
using Pair=array<int,2>;
using Frame=array<Word,3>;
using Poly=array<int,6>;
using Counts=array<int64_t,4>;
constexpr Pair slot[7]={{0,0},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
static void require(bool b){if(!b)abort();}
static A normal(A v,A w){
    return {v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0]};
}
static int apply3(A v,A w){return v[0]*w[0]+v[1]*w[1]+v[2]*w[2];}
struct Span{
    A x{},y{};
    int d=0;
    bool take(A v){
        if(y!=A{})d=abs(apply3(v,y));
        else if(x!=A{})y=normal(x,v);
        else x=v;
        return d!=0;
    }
};
static Poly cyclic(const Word& x,const Word& y){
    int r[9]{};
    for(int j:{0,6})for(int i=0;i<6;i++)for(int k=0;k<6;k++){
        int a=i/2+(i%2)*3,b=k/2+(k%2)*3;
        r[(a-b+9)%9]+=x[i+j]*y[k+j];
    }
    return {r[0]-r[6],r[1]-r[7],r[2]-r[8],r[3]-r[6],r[4]-r[7],r[5]-r[8]};
}
static bool survives(const Frame& T){
    bool rational=true,one=true;
    Poly line{};
    int head=-1;
    for(int i=0;i<3;i++)for(int j=0;j<=i;j++){
        Poly u=cyclic(T[i],T[j]),v=cyclic(T[j],T[i]);
        for(int r=1;r<6;r++)if(u[r]+v[r])rational=false;
        for(int r=0;r<6;r++)u[r]-=v[r];
        if(head<0){
            for(int r=0;r<6;r++)if(u[r]){head=r;line=u;break;}
        }else{
            for(int r=0;r<6;r++)if(u[r]*line[head]!=u[head]*line[r])one=false;
        }
        if(!one&&!rational)return false;
    }
    return true;
}
static bool high(const Frame& T,int d){
    // Any three independent rows with minor d bound the denominators.
    for(int a=0;a<=d;a++)for(int b=-d;b<=d;b++)for(int c=-d;c<=d;c++){
        int count=0;
        for(int t=0;t<12;t+=2){
            int x=a*T[0][t]+b*T[1][t]+c*T[2][t];
            int y=a*T[0][t+1]+b*T[1][t+1]+c*T[2][t+1];
            if(x%d||y%d||abs(x)>d||abs(y)>d||abs(x-y)>d)break;
            count+=bool(x||y);
            if(t==10&&count>=5)return true;
        }
    }
    return false;
}
using Map=array<vector<A>,841>;
struct Check {
    Counts count{};
    vector<array<int,6>> totals;
    A coeff{};
    Frame f{};
    int denom=0,index=0;
    Map table;
    static int code(int a,int b){return 29*(14+a)+14+b;}
    void load(){
        Word w;
        while(cin>>w[0]){
            array<int,6> key{};
            for(int i=1;i<12;i++)require(bool(cin>>w[i]));
            for(int i=0;i<6;i++){
                require(abs(w[2*i])<=14&&abs(w[2*i+1])<=14);
                key[i]=code(w[2*i],w[2*i+1]);
            }
            totals.push_back(key);
        }
        require(cin.eof()&&totals.size()==43134);
    }
    void extend(int j,A codes){
        if(j<6){
            for(A col:table[totals[index][j]]){
                A z;
                for(int i=0;i<3;i++){
                    auto [x,y]=slot[col[i]];
                    f[i][2*j]=x;
                    f[i][2*j+1]=y;
                    z[i]=7*codes[i]+col[i];
                }
                extend(j+1,z);
            }
            return;
        }
        count[0]++;
        Span s;
        for(int i=11;i>=0;i--)if(s.take({f[0][i],f[1][i],f[2][i]}))break;
        if(!s.d)return;
        count[1]++;
        require(s.d%denom==0);
        if(!survives(f))return;
        count[2]++;
        if(!high(f,s.d))return;
        count[3]++;
        cout<<index;
        for(int a:coeff)cout<<" "<<a;
        cout<<" "<<denom;
        for(int k:codes)cout<<" "<<k;
        cout<<"\n";
    }
    void run(int d,A z){
        // Each row of the frame is a trit vector with integral image
        // between -14 and 14. They must span the full coordinate space.
        Span s;
        for(int k=1;k<=13;k++){
            A a{(k+13)/9-1,(k+13)/3%3-1,(k+13)%3-1};
            int v=apply3(z,a);
            if(v%d==0&&abs(v)<=14*d&&s.take(a))break;
        }
        if(!s.d)return;
        coeff=z;denom=d;
        for(auto& v:table)v.clear();
        for(int i=0;i<7;i++)for(int j=0;j<7;j++)for(int k=0;k<7;k++){
            int x=apply3(z,{slot[i][0],slot[j][0],slot[k][0]});
            int y=apply3(z,{slot[i][1],slot[j][1],slot[k][1]});
            if(x%d||y%d||abs(x)>14*d||abs(y)>14*d)continue;
            table[code(x/d,y/d)].push_back({i,j,k});
        }
        for(index=0;index<int(totals.size());index++){
            bool ok=true;
            for(int t:totals[index])if(table[t].empty()){ok=false;break;}
            if(ok)extend(0,{});
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Check C;C.load();
    for(int d=1;d<=4;d++)for(int c=1;c<=37*d;c++)for(int b=1;b<=c;b++)for(int a=0;a<=b;a++)
        if(gcd(d,gcd(a,gcd(b,c)))==1)C.run(d,{a,b,c});
    for(auto i:C.count)cerr<<i<<" ";
    cerr<<endl;
    require(C.count==Counts{6135337,6134033,11448,9551});
}
