// Audit each prefix by a lower bound for the two complete projected words.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <algorithm>
using namespace std;
using I=int64_t;
static I B[12][12][12],energy,solutions,prefixes;
static int data37[12][74],choice[12],lower[12],upper[12];
static void need(bool x){if(!x)exit(2);}
static void point(){
    int a[74],e=0;int mass[2]={};
    for(int i=0;i<74;i++){
        int r=0;
        for(int j=0;j<12;j++)r+=data37[j][i]*choice[j];
        if(r%37||abs(r)>333||(r%2)==0)return;
        int x=r/37;
        a[i]=x;e+=x*x;mass[i/37]+=x;
    }
    need(mass[0]==1&&mass[1]==1);
    if(e!=650)return;
    energy++;
    for(int s=18;s>=1;s--){
        int v=0;
        for(int j=0;j<37;j++){
            int k=(j+s)%37;
            v+=a[j]*a[k]+a[37+j]*a[37+k];
        }
        if(v!=-18)return;
    }
    solutions++;
    cout<<"solution37";
    for(int x:a)cout<<" "<<x;
    cout<<endl;
}
static void search(int n){
    prefixes++;
    I h=0,g=0;
    const auto& M=B[n];
    for(int i=0;i<n;i++){
        I x=choice[i];
        h+=M[i][i]*x*x;
        for(int j=0;j<i;j++)h+=2*M[i][j]*x*choice[j];
        g+=2*M[n][i]*x;
    }
    I target=32*37*37*650+(9*n+1)*(9*n+1);
    for(I t=lower[n];t<=upper[n];t+=2){
        I q=h+t*(g+t*M[n][n]);
        if(q>target||(n==11&&q!=32*37*37*650))continue;
        choice[n]=int(t);
        if(n==11)point();else search(n+1);
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int s;
    while(cin>>s){
        int w[37],c;
        for(int& x:w)cin>>x;
        cin>>c;
        for(auto& v:data37)for(int& x:v)cin>>x;
        for(int n=1;n<=11;n++)for(int j=0;j<=n;j++)for(int l=0;l<=j;l++)cin>>B[n][j][l];
        need(bool(cin));
        choice[0]=1;
        for(int n=1;n<=11;n++){
            lower[n]=-9;upper[n]=9;
            for(int i=38;i<74;i++)if(data37[n][i]==37){
                lower[n]=max(lower[n],-9-2*w[i-37]);
                upper[n]=min(upper[n],9-2*w[i-37]);
            }
        }
        prefixes=energy=solutions=0;search(1);
        cout<<"audit "<<s<<" "<<c<<" "<<prefixes<<" "<<energy<<" "<<solutions<<endl;
    }
    need(cin.eof());
}
