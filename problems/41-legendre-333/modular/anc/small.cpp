// Direct cyclic Fourier tests for the small auxiliary cases.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using V=array<int,3>;
using Data=array<int,333>;
static int c[333],ix[9][37];
static long long tests,checks;
static void need(bool t){if(!t){cerr<<"unexpected residual\n";exit(2);}}
static int q(V x){return (x[0]*x[0]+x[1]*x[1]+x[2]*x[2])/2;}
static Data f;
static vector<vector<int>> ds;
static vector<V> vals;
static int scale,both;
static bool fail(){
    ++tests;
    vector<int> I;
    int L=167000000/scale;
    for(int i=0;i<333;i++)if(f[i]){I.push_back(i);L+=abs(f[i]);}
    for(int j=1;j<=166;j++)if(j%3&&j%37){
        int x=0;
        for(int i:I)x+=c[i*j%333]*f[i];
        if(x < -L||(both&&x>L))return true;
    }
    return false;
}
static void put(int t,int j,V x){
    for(int i=0;i<3;i++){
        int k=ix[t+3*i][j];
        f[k]=f[333-k]=x[i];
    }
}
static void generate(int s,int used,int limit,int a,int b,int t){
    if(used){
        if(!t){
            if(!a)need(fail());
        }else if((a||b)&&used+q({a,b,-a-b})<=limit){
            put(1,0,{-a,-b,a+b});need(fail());put(1,0,{});
        }
    }
    for(int i=s;i<int(ds.size());i++){
        int copies=ds[i].size();
        for(auto v:vals){
            int next=used+copies*q(v);
            if(next+(t?copies*copies:0)>limit)continue;
            for(int j:ds[i])put(t,j,v);
            generate(i+1,next,limit,a+copies*v[0],b+copies*v[1],t);
            for(int j:ds[i])put(t,j,{});
        }
        if(!s)break;
    }
}
static void aux(int h,int m,bool absval,int t){
    scale=m;both=absval;tests=0;
    ds.clear();vals.clear();f.fill(0);
    bool mark[37]{};
    for(int i=1;i<37;i++)if(!mark[i]){
        vector<int> sites{i};
        if(h==3)sites={i,10*i%37,26*i%37};
        if(h==2&&t)sites.push_back(37-i);
        for(int x:sites){mark[x]=true;if(!t)mark[37-x]=true;}
        ds.push_back(sites);
    }
    int B=t?(27889/((absval?9:3)*m*m)-1):27889/(6*m*m);
    for(int a=-5;a<=5;a++)for(int b=-5;b<=5;b++){
        V v{a,b,-a-b};
        if(q(v)&&q(v)<=B&&(!(!t&&h==2)||v[1]==v[2]))vals.push_back(v);
    }
    if(!t||B>=h*h+h)generate(0,0,B,0,0,t);
    cout<<"aux "<<h<<" "<<m<<" "<<t<<" "<<both<<" "<<tests<<endl;
}
static int x[6];
static long long visits;
static Data tab[6][9][15];
static int partial[6][9][37];
static void imaginary(int i,Data& sofar){
    if(i==6){
        visits++;
        for(int k=1;k<=36;k++)if(sofar[k]<-6680600)return;
        for(int a:sofar)need(!a);
        for(int a:x)need(!a);
        checks++;return;
    }
    int a=x[i];
    for(int b=-6;b<=6;b++){
        if(3*q({a,b,-a-b})*25*25>=27889)continue;
        Data y{};
        auto& z=tab[i][a+4][b+7];
        for(int k=1;k<=36;k++)y[k]=sofar[k]+z[k];
        imaginary(i+1,y);
    }
}
static void realpart(int i,int sum){
    if(i<6){
        for(int a=-4;a<=4;a++){
            if(abs(sum+a)>4*(5-i))continue;
            x[i]=a;
            realpart(i+1,sum+a);
        }
    }else{
        need(!sum);
        for(int k=1;k<=18;k++){
            int u=0;
            for(int j=0;j<6;j++)u+=partial[j][x[j]+4][k];
            if(u< -13362000)return;
        }
        Data start{};imaginary(0,start);
    }
}
static void periods(){
    bool used[37]{};int n=0;
    for(int j=1;j<37;j++)if(!used[j]){
        // Natural representatives. Evaluate the six columns and their opposites directly.
        for(int v:{j,j*10%37,j*26%37}){
            used[v]=used[37-v]=true;
            for(int a=-4;a<=4;a++)for(int k=1;k<=36;k++){
                for(int b=-6;b<=6;b++){
                    V word{a,b,-a-b};
                    for(int s=0;s<3;s++)
                        tab[n][a+4][b+7][k]+=2*word[s]*c[(111*s+9*v*k)%333];
                }
                V word{2*a,-a,-a};
                for(int s=0;s<3;s++)partial[n][a+4][k]+=2*word[s]*c[(111*s+9*v*k)%333];
            }
        }
        n++;
    }
    need(n==6);
    realpart(0,0);
    need(checks==1);
    cout<<"periods "<<visits<<" "<<checks<<endl;
}
int main(){
    int h;need(bool(cin>>h)&&h==25846028);
    for(int& t:c)need(bool(cin>>t)&&abs(t)<=1000000);
    for(int i=0;i<333;i++)ix[i%9][i%37]=i;
    periods();
    aux(1,49,1,0);aux(2,19,1,0);aux(3,21,1,0);
    aux(1,49,0,1);aux(2,25,0,1);aux(3,25,0,1);
    aux(1,49,1,1);aux(2,19,1,1);aux(3,21,1,1);
}
