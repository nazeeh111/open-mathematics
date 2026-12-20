#include <iostream>
#include <algorithm>
#include <array>
#include <fstream>
#include <set>
#include <string>
using namespace std;
set<string> good;
long long total=0;
constexpr int N=11;
struct Stack {
 int rank[2*N+1]={};
 int at(int a) const {return rank[a+N];}
 bool cross(int x,int y,int u,int v) const{
    int l=at(x),h=at(y);
    if(l>h)swap(l,h);
    return (l<at(u)&&at(u)<h)!=(l<at(v)&&at(v)<h);
 }
 bool valid(int n) const{
    for(int t=1;t<n;t++)if(cross(n,-n,t,-t))return false;
    if(n>1&&cross(n,n-1,-n,1-n))return false;
    for(int i=n-2;i>1;i-=2)for(int s:{-1,1})for(int r:{-1,1})
        if(cross(n*s,(n-1)*s,i*r,(i-1)*r))return false;
    return true;
 }
 bool bit(int a,int b) const {return (at(a)>at(b))^((abs(a)-1+(a<0))%2);}
 char letter(int n) const {
    int d[]={bit(n-1,n),bit(n,-n),bit(1-n,-n),bit(n-1,1-n)};
    int sum=d[0]+d[1]+d[2]+d[3];
    if(sum!=1&&sum!=3)abort();
    for(int i=0;i<4;i++)if(d[i]==(sum==1))return "NESW"[i];
    abort();
 }
 void add(int n,int stop,string w)const{
    if(n>stop){good.insert(w);total++;return;}
    for(int i=0;i<2*n;i++)for(int j=i+1;j<2*n;j++)for(int s:{-1,1}){
        Stack a;
        for(int t=1-n;t<n;t++)if(t){
           int v=at(t);
           v+=(v>=i);v+=(v>=j);a.rank[t+N]=v;
        }
        a.rank[N+s*n]=i;a.rank[N-s*n]=j;
        if(n==1&&!a.bit(1,-1))continue;
        if(a.valid(n))a.add(n+1,stop,n>1?w+a.letter(n):w);
    }
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2; int n=atoi(argv[1]);if(n<1||n>N)return 1;
 Stack{}.add(1,n,"");
 cerr<<n<<" "<<total<<" "<<good.size()<<endl;for(auto&s:good)cout<<s<<"\n";
}
