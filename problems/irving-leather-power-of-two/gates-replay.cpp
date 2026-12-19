// A second calculation of the gate bound. Work with complete runs of
// changes on a fixed partition. No forward state records the antichain
// counts on a pair of units.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace {
using namespace std;
constexpr int last=56;
using Six=array<int,6>;
using Bounds=array<int,17>;

void take(int& v,int x){v=max(v,x);}

int balanced(int d,int n){
    int p=1;
    for(int i=0;i<d;++i)p*=(n+i)/d;
    return p;
}
int frame(int r){return balanced(4,r+4);}
int duet(int r){return balanced(2,r+2);}

int second(int n){
    int a=n/3,b=(n+1)/3,c=(n+2)/3;
    int p=a*b+(a+b)*c;
    if(n>15)p=min(p,10*n-72);
    return p;
}
int third(int n){
    int p=balanced(3,n);
    if(n==14 || n==15)p=min(p,(4*second(n)+12*n-144)/3);
    if(n>15)p=min(p,(19*second(n)+54*n-648)/15);
    return p;
}

int stripped(int r,int extra,int chosen){
    int h=min((extra+min(extra,20-r))/4,min(10,16-r));
    int most=0;
    for(int j=0;j<=min(h,min(8,14-r));++j){
        int p;
        if(j<=(r==8?4:6))p=balanced(2,h);
        else p=j*(h-j)+balanced(2,h-j);
        take(most,p+2*j);
    }
    return chosen*(balanced(3,3+r-chosen)+h+most);
}

// Remove one block at each specified boundary, or bound by the
// antichains in the strict interior and their possible extensions.
int box(int left,int mid,int right=0){
    int n=left+mid+right;
    int z=0;
    for(int i=max(1,left-6);i<=min(2,left-3);++i){
        int first=stripped(left,n-left,i);
        int lo=right?max(1,right-6):0,hi=right?min(2,right-3):0;
        for(int j=lo;j<=hi;++j){
            int q=n-i-j;
            int f=first+(right?stripped(right,n-right,j):0);
            take(z,1+q+second(q)+third(q)+f);
        }
    }
    int spare=frame(left);
    if(right)spare+=frame(right)-1+4*(left+right+min(left,right));
    return min(z,spare+third(mid)+(right?25:9)*mid+(right?5:3)*second(mid));
}

// Starting and ending frames may share a block, of length l.
int triples(int l,int x,int y,int mid){
    int p=balanced(2,mid);
    if(mid>=4)p=min(p,3*mid-8);
    for(int i=0;i<3;++i)p+=((x+i)/3)*((y+i)/3);
    p+=mid*((x+2)/3+(y+2)/3);
    return (l+1)*(balanced(3,y+3)-1+mid+p);
}

// Enumerate one chain vector, then fill the other by decreasing
// marginal gain. The table in gates-count.cpp uses different loops.
int joined[9][17][17];
void fill(int r,Six m,Six v,int i,int p){
    if(i!=6){
        for(int x=0;x<=min(10-m[i],20-r-p);++x){
            v[i]=x;
            fill(r,m,v,i+1,p+x);
        }
        return;
    }
    vector<int> gains(16,0);
    for(int k=0;k<6;++k)
        for(int j=0;j<min(10-m[k],12-m[k]-v[k]);++j)
            gains.push_back(v[5-k]);
    sort(gains.rbegin(),gains.rend());
    int z=0;
    for(int j=1;j<=16;++j){
        z+=gains[j-1];
        take(joined[r][p][j],z);
    }
}

// A half of a run may be unchanged. Record the start and end lengths,
// total steps in gates, extra antichains and the presence of an
// intermediate gate. Only the largest gain per such choice is needed.
struct Path {int out,len,gain,flag;};
vector<Path> paths(int a){
    int value[13][5][2];
    for(auto& i:value)for(auto& j:i)j[0]=j[1]=-1;
    value[0][a][0]=0;
    vector<Path> p;
    for(int used=0;used+a<=12;++used)
        for(int t=2;t<=4;++t)for(int b=0;b<2;++b){
            int v=value[used][t][b];
            if(v<0)continue;
            p.push_back({t,used,v,b});
            for(int cost=2;used+cost+a<=12;++cost)
                for(int d=2;d<=min(4,cost);++d)
                    take(value[used+cost][d][b||cost>d],v+cost+balanced(2,d));
        }
    return p;
}

// Route key = length added, final frame weight, intermediate indicator.
// The 17 values include interaction with the next piece, if present.
using Dest=tuple<int,int,int>;
map<Dest,Bounds> route[9][17];

void prepare(int r){
    Six b{};
    for(int i=0;i<4;i++)b[i]=i<r-4?2:1;
    Six m{};
    int j=0;
    for(int x=0;x<4;x++)for(int y=x+1;y<4;y++)m[j++]=b[x]+b[y];
    fill(r,m,Six{},0,0);
    for(int a=2;a<=4;++a){
        int l=r-a;
        if(l<2||l>4)continue;
        auto P=paths(a),Q=paths(l);
        for(auto s:P)for(auto t:Q){
            int d=s.len+t.len;
            if(d==0)continue;
            Dest dest{d,s.out+t.out,s.flag||t.flag};
            for(int u=0;u<=min(10,12-s.len)-a;u++)
                for(int v=0;v<=min(10,12-t.len)-l;v++){
                    auto& w=route[r][u+v][dest];
                    int x=duet(a)+u, y=duet(l)+v;
                    int A=x+s.gain,B=y+t.gain,g=A*B-x*y;
                    // Brute force the two possible crossing demands.
                    int c=min(12-a-s.len-u,10-s.out);
                    int e=min(12-l-t.len-v,10-t.out);
                    for(int i=0;i<=c;++i)for(int k=0;k<=e;++k)
                        if(i+k<=16)take(w[i+k],g+i*(B-duet(t.out))+k*(A-duet(s.out)));
                }
        }
    }
    for(int p=0;p<=16;++p){
        if(p>0){
            for(int b=0;b<=16;++b)
                take(joined[r][p][b],joined[r][p-1][b]);
            for(auto& [e,z]:route[r][p-1]){
                auto& w=route[r][p][e];
                for(int b=0;b<=16;++b)take(w[b],z[b]);
            }
        }
        for(auto& [e,z]:route[r][p]){
            (void)e;
            for(int b=1;b<=16;++b)take(z[b],z[b-1]);
        }
    }
}

// In and out bounds for pieces with chain vectors. They include the
// old count. An output also includes the crossing contribution.
int inCost[57][2][9][17],outCost[57][2][9][17],answer[57][2];
void verify(){
    for(int r=4;r<=8;r++)prepare(r);
    for(int n=4;n<=last;n++){
        for(int r=4;r<=min(8,n);++r)
            take(inCost[n][n>r][r][min(n-r,20-r)],box(r,n-r));
        for(int flag:{0,1})for(int r=4;r<=8;++r){
            auto& ready=outCost[n][flag][r];
            for(int p=0;p<=20-r;++p){
                int z=inCost[n][flag][r][p];
                if(!z)continue;
                for(int b=0;b<=20-r;++b)take(ready[b],z+joined[r][p][b]);
                for(auto& [dest,v]:route[r][p]){
                    auto [d,t,f]=dest;
                    if(n+d>last)continue;
                    // When a new partition is used at the next change,
                    // its two groups are empty.
                    take(inCost[n+d][flag||f][t][0],z+v[0]);
                    for(int b=0;b<=20-t;++b)
                        take(outCost[n+d][flag||f][t][b],z+v[b]);
                }
            }
            if(!ready[0])continue;
            for(int k=0;k<=last-n;++k){
                take(answer[n+k][flag||k],ready[min(20-r,k)]+box(r,k)-frame(r));
                for(int t=4;t+k+n<=last&&t<=8;t++)
                    take(inCost[n+t+k][flag||k][t][min(20-t,k+r)],
                         ready[min(20-r,k+t)]+box(r,k,t)-frame(r));
                for(int l=1;l<=2;l++)if(r-l>=3&&r-l<=6)
                    for(int j=3;j<=6&&j+r-l+k<=30&&n+j+k<=last;j++)
                        take(inCost[n+j+k][flag||k][l+j][min(20-l-j,r-l+k)],
                             ready[min(20-r,j+k)]+triples(l,r-l,j,k));
            }
        }
    }
}
}

int main(int argc,char**argv){
    assert(argc==2);
    verify();
    ifstream f(argv[1]);
    string text;
    assert(getline(f,text));
    for(int n=4;n<=last;n++){
        assert(getline(f,text));
        istringstream row(text);
        int k,a,b,x,y,w;
        assert(row>>k>>a>>b>>x>>y>>w);
        assert(k==n&&x==answer[n][0]&&y==answer[n][1]&&w==1+n+second(n)+third(n));
    }
    assert(getline(f,text)&&text=="upper bound 1713"&&!getline(f,text));
    printf("53 rows, 159 bounds agree with the calculation by runs\n");
}
