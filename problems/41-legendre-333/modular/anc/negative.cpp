// Independent verification by negative integer tests, without determinant recurrences.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z=int64_t;
using Big=__int128_t;
using C=array<int,2>;
static void need(bool t){if(!t){cerr<<"uncertified branch\n";exit(2);}}
constexpr int N=333;
struct Audit{
    int A[N][N];
    double L[N][N];
    C row[N];
    int mult,len,side;
    vector<C> letters;
    int choice[2]{};
    int states=0,bad=0;
    int solutions=0;
    bool extend(int t){
        for(int j=0;j<=t;j++){
            double x=A[t][j],u=0;
            for(int k=0;k<j;k++)u+=L[t][k]*L[j][k];
            x-=u;
            if(j<t)L[t][j]=x/L[j][j];
            else if(x>0){L[t][t]=sqrt(x);return true;}
            else{
                double y[N];y[t]=1;double peak=1;
                for(int i=t-1;i>=0;i--){
                    double z=0;
                    for(int h=i+1;h<=t;h++)z-=y[h]*L[h][i];
                    y[i]=z/L[i][i];peak=max(peak,abs(y[i]));
                }
                need(isfinite(peak));
                Z v[N];
                for(int i=0;i<=t;i++){
                    v[i]=llround((y[i]/peak)*1073741824.);
                    need(abs(v[i])<=1073741824);
                }
                Big z=0;
                for(int i=0;i<=t;i++){
                    Z s=Z(A[i][i])*v[i];
                    for(int h=0;h<i;h++)s+=2*Z(A[i][h])*v[h];
                    z+=Big(s)*v[i];
                }
                need(z<0);bad++;return false;
            }
        }
        need(false);return false;
    }
    bool append(int k){
        for(int j=0;j<=k;j++){
            auto [a,b]=row[k-j];
            int s=k==j?1:mult;
            if(side==1)A[k][j]=s*a;
            else{
                // T[i,j] = c_(j-i) for i <= j. Trace of e_i^* e_j times c.
                A[2*k][2*j]=A[2*k+1][2*j+1]=s*(2*a-b);
                A[2*k][2*j+1]=s*(2*b-a);
                A[2*k+1][2*j]=-s*(a+b);
            }
        }
        for(int j=0;j<side;j++)if(!extend(side*k+j))return false;
        return true;
    }
    void search(int k){
        states++;
        if(k==len){
            need(side==1);
            vector<int> support;
            for(int i=1;i<=len/2;i++)if(row[i][0])support.push_back(i*row[i][0]);
            need(support==vector<int>{-1}||(len==9&&support==vector<int>{-1,2,-3}));
            need(accumulate(support.begin(),support.end(),0,[](int s,int j){return s+(j>0?1:-1);})==-1);
            int pos=int(support.size()>1);
            need(++choice[pos]==1);solutions++;return;
        }
        if(k>len/2){
            auto [a,b]=row[len-k];row[k]={a-b,-b};
            if(append(k))search(k+1);
            return;
        }
        for(auto t:letters){
            if(k==1&&((side==1&&t[0]!=-1)||(side==2&&t==C{})))continue;
            row[k]=t;
            if(side==2&&k==len/2){
                int s=0;
                for(int j=1;j<=k;j++)s+=2*row[j][0]-row[j][1];
                if(s)continue;
            }
            if(append(k))search(k+1);
        }
    }
    void work(int m,int d,bool real){
        len=d;mult=m;side=m==75?1:2;
        row[0]={167,0};need(append(0));
        if(side==1)letters={{-1,0},{0,0},{1,0}};
        else for(int a=-10;a<=10;a++)for(int b=-10;b<=10;b++){
            // For a zero-sum triple (a,b,-a-b), c = (2a+b)+(a+2b)omega.
            int x=2*a+b,y=a+2*b;
            if(m*m*(a*a+a*b+b*b)*3>=167*167)continue;
            if(real&&y)continue;
            letters.push_back({x,y});
        }
        search(1);
        need(side==2?solutions==0:solutions==1+(len==9));
        cout<<"Toeplitz "<<m<<" "<<d<<" "<<letters.size()<<" "<<states<<" "<<bad<<" "<<solutions<<endl;
    }
};
static Audit a;
int main(){
    for(int d:{3,9,37,111,333}){
        a=Audit{};a.work(75,d,true);
    }
    a=Audit{};a.work(49,37,false);
    a=Audit{};a.work(25,37,true);
}
