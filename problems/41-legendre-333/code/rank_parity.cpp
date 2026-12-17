// Complete the other congruence by a lattice translate of prescribed parity.
// Independent of the calculation with two lists over F_167.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
namespace {
using Z=int64_t;
constexpr int R=32768;
using Word=array<int,36>;
using C=array<int,6>;
using Mask=uint64_t;
void require(bool ok) {
    if(!ok){cerr<<"invalid parity data\n"; exit(2);}
}
struct Offset {
    C center;
    Word shift,alpha;
};
int tag;
int basis[36][36],mu[36][36],h[36];
Mask inv[36];
int norm(int a,int b){return a*a+b*b-a*b;}
int letter(int a,int b){
    if(!a&&!b)return 0;
    if(a==1&&b==0)return 1;
    if(a==0&&b==1)return 2;
    if(a==-1&&b==-1)return 3;
    if(a==-1&&b==0)return 4;
    if(a==0&&b==-1)return 5;
    if(a==1&&b==1)return 6;
    return -1;
}
Z calls=0,leaves=0,shorts=0,both=0,valid=0;
struct Search {
    int n[36],par[36],id,q;
    Word first;
    const Offset* add;
    void finish(){
        ++leaves;
        Word x=add->shift;
        for(int t=0;t<36;t++)if(n[t]){
            for(int i=0;i<36;i++)x[i]+=n[t]*basis[t][i];
        }
        int u=0;
        for(int i=0;i<18;i++){
            require(abs(x[i])<20000&&abs(x[i+18])<20000);
            int cost=norm(x[i],x[i+18]);
            if(cost>54-q-u)return;
            u+=cost;
        }
        ++shorts;
        if(tag&&u<=26)return;
        ++both;
        int m=0;
        string w(39,'?');
        for(int i=0;i<18;i++){
            int k=(i/6)*13+i%6;
            int a=first[i],b=first[i+18],c=x[i],d=x[i+18];
            require((a+c)%2==0&&(b+d)%2==0);
            int f=letter((a+c)/2,(b+d)/2);
            int s=tag?letter((a-c)/2,(b-d)/2):letter((c-a)/2,(d-b)/2);
            if(min(f,s)<0)return;
            m+=(f!=0)+(s!=0);w[k]=char(48+f);w[k+6]=char(48+s);
        }
        require(2*m==q+u);
        for(int i=0;i<3;i++){
            int l=letter(add->center[i*2],add->center[i*2+1]);
            require(l>=0);w[i*13+12]=char(48+l);
        }
        ++valid;
        cout<<"word "<<id<<" "<<w<<"\n";
    }
    void search(int j,Z room,int error){
        if(j<0){finish();return;}
        ++calls;
        Z v=add->alpha[j];
        for(int k=j+1;k<36;k++)v+=Z(n[k])*mu[j][k];
        // The true scaled offset differs from v by at most error.
        // Rounding the square root is immaterial; integer comparisons
        // certify the inclusive radius for every node.
        Z limit=(room*R*R)/h[j];
        Z r=Z(sqrt(double(limit)));
        while((r+1)*(r+1)<=limit)++r;
        while(r*r>limit)--r;
        Z width=r+error;
        Z left=-width-v,right=width-v;
        int begin=int(left>0?(left+R-1)/R:left/R);
        int end=int(right<0?(right-R+1)/R:right/R);
        if((begin-par[j])%2)++begin;
        for(int k=begin;k<=end;k+=2){
            n[j]=k;require(abs(k)<=500);
            Z b=max(Z(0),abs(k*Z(R)+v)-error);
            Z cost=(b*b*h[j])/(Z(R)*R);
            require(cost<=room);
            search(j-1,room-cost,error+abs(k));
        }
    }
    void read(const string& w){
        require(w.size()==18);
        Mask mask=0;int t=0;
        for(int i=0;i<18;i++){
            int code=w[i]-'a';
            require(code>=0&&code<25);
            int a=code/5-2,b=code%5-2;
            first[i]=a;first[i+18]=b;
            if(a%2)mask^=inv[i];
            if(b%2)mask^=inv[i+18];
            t+=norm(a,b);
        }
        require(t==q&&q>=1&&q<=27);
        for(int i=0;i<36;i++)par[i]=int(mask>>i)&1;
    }
};
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int nc;
    require(bool(cin>>tag>>nc)&&tag>=0&&tag<=3&&nc>0);
    for(int j=0;j<36;j++){
        require(bool(cin>>inv[j]>>h[j])&&h[j]>=R&&h[j]<64*R);
        for(int i=0;i<36;i++)require(bool(cin>>basis[j][i])&&abs(basis[j][i])<20);
        for(int i=0;i<j;i++)require(bool(cin>>mu[i][j])&&abs(mu[i][j])<=R);
    }
    vector<Offset> cs(nc);
    for(auto& c:cs){
        for(int& x:c.center)require(bool(cin>>x)&&abs(x)<=1);
        for(int& x:c.shift)require(bool(cin>>x)&&x%2==0&&abs(x)<=2);
        for(int& x:c.alpha)require(bool(cin>>x)&&abs(x)<64*R);
    }
    string w;
    Search t{};
    int rows=0;
    while(cin>>t.id>>t.q>>w){
        t.read(w);
        for(auto& c:cs){
            t.add=&c;
            t.search(35,2*Z(54-t.q)*R,1);
        }
        ++rows;
    }
    require(cin.eof()&&rows>0);
    cout<<"done "<<tag<<" "<<rows<<" "<<calls<<" "<<leaves<<" "<<shorts<<" "<<both<<" "<<valid<<endl;
    cerr<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
