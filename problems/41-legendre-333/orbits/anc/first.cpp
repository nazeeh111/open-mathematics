// Independently join the four cosets by the three total sums.
// Reduce by the order-three shift on each projected column pattern.
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <map>
#include <set>
#include <iostream>
#include <string>
#include <cstdint>
using namespace std;
using T=array<int,3>;
using Data=array<int,27>;
using Word=array<int,111>;
using I=int64_t;
static int cosine[333];
static int combined[4]{};
struct Letter{
    int slope;
    Data values;
    T totals;
};
static vector<Letter> list[19];
static int mod(int n,int d){return (n%d+d)%d;}
static void alphabet(){
    for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
        T p{a,b,c};
        for(int d=0;d<=2;d++){
            if(d&&a==b&&b==c)continue;
            Letter v{};v.slope=d;
            for(int h=0;h<9;h++)for(int i=0;i<3;i++){
                int u=p[mod(i-d*h,3)];v.values[3*h+i]=u;v.totals[i]+=u;
            }
            list[9+a+b+c].push_back(v);
        }
    }
}
static vector<array<int,4>> weights(){
    vector<array<int,4>> W;
    for(int a=-7;a<=7;a+=2)for(int b=-7;b<=7;b+=2)for(int c=-7;c<=7;c+=2){
        int d=-a-b-c;
        if(a*a+b*b+c*c+d*d>68)continue;
        array<int,4> w{a,b,c,d};string best(4,'z');
        for(int k=0;k<4;k++){
            string v;
            for(int x:w)v+=char(64+(x<0?abs(x):9+x));
            if(v<best)best=v;
            rotate(w.begin(),w.begin()+1,w.end());
        }
        if(best[0]-64!=abs(a))continue;
        string v;for(int x:w)v+=char(64+(x<0?abs(x):9+x));
        if(v!=best)continue;
        W.push_back(w);
    }
    return W;
}
static T sum(T a,T b){for(int i=0;i<3;i++)a[i]+=b[i];return a;}
static void make(const array<int,4>& w,int label,int id,T goal,T center){
    using Side=array<const Letter*,2>;
    map<T,vector<Side>> right;
    for(auto& a:list[9+w[2]])for(auto& b:list[9+w[3]])right[sum(a.totals,b.totals)].push_back({&a,&b});
    int raw=0,constant=0,orbits=0,power=0;
    T target{};for(int k=0;k<3;k++)target[k]=goal[k]-center[k];
    int index[4][9][3];
    for(int r=0;r<4;r++)for(int h=0,l=1<<r;h<9;l=l*16%37,h++){
        for(int t=0;t<3;t++){
            int m=l;
            while(m%3!=t)m+=37;
            index[r][h][t]=m;
        }
    }
    for(auto& a:list[9+w[0]])for(auto& b:list[9+w[1]]){
        T need=target;
        for(int r=0;r<3;r++)need[r]-=a.totals[r]+b.totals[r];
        auto it=right.find(need);if(it==right.end())continue;
        for(auto& pair:it->second){
            raw++;
            const Letter* q[4]={&a,&b,pair[0],pair[1]};
            int k=0;
            while(k<4&&!q[k]->slope)k++;
            if(k==4)constant++;
            bool ok=true;
            for(int j=1;j<3&&k<4;j++)if(lexicographical_compare(
                    q[k]->values.begin()+3*j,q[k]->values.begin()+3*j+3,
                    q[k]->values.begin(),q[k]->values.begin()+3))ok=false;
            if(!ok)continue;
            if(k<4)orbits++;
            Word A{};
            for(int t=0;t<3;t++)A[37*t]=center[t];
            for(int j=0;j<4;j++)for(int h=0;h<9;h++)for(int t=0;t<3;t++)
                A[index[j][h][t]]=q[j]->values[3*h+t];
            for(int i=0,l=1;i<12;i++,l=2*l%37){
                I x=0,y=0;
                for(int j=0,r=0;j<111;j++){
                    x+=cosine[r]*A[j];
                    y+=cosine[r>=222?r-222:r+111]*A[j];
                    r=(r+9*l+111)%333;
                }
                if((2*x+y)*(2*x+y)+3*y*y>3*25846400LL*25846400LL){ok=false;break;}
            }
            if(!ok)continue;
            power++;
            cout<<label<<" "<<id<<" ";
            for(int i=0;i<111;i++){
                assert(A[i]!=0&&A[i]==A[10*i%111]);
                cout<<(A[i]+3)/2;
            }
            cout<<'\n';
        }
    }
    assert(raw==constant+3*orbits);
    combined[0]+=raw;combined[1]+=constant;combined[2]+=orbits;combined[3]+=power;
}
int main(){
    ios::sync_with_stdio(false);
    alphabet();
    int t;cin>>t;assert(t==25846028);for(int& v:cosine)cin>>v;
    auto W=weights();
    array<array<int,4>,11> F;
    for(auto& w:F){
        for(int& v:w)cin>>v;
        assert(find(W.begin(),W.end(),w)!=W.end());
    }
    for(int j=0;j<8;j++){
        T goal{},center{};
        for(int&v:goal)cin>>v;
        for(int&v:center)cin>>v;
        assert(cin);
        for(int k=0;k<11;k++)make(F[k],k,j,goal,center);
    }
    assert(combined[0]==2756915&&combined[1]==4475);
    assert(combined[2]==917480&&combined[3]==27033);
}
