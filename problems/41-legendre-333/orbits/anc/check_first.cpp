#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using I=int64_t;
using Tri=array<int,3>;
using Four=array<int,4>;
static int cs[333],freq[12];
static constexpr I limit=25846400;
static bool over(I a,I b){return 4*(a*a+a*b+b*b)>3*limit*limit;}
struct Col{
    Tri p;
    int d;
    Tri left;
    int X[12],Y[12];
};
static int pt[4][9];
static vector<Col> options[4][19];
static void init(){
    int l=1;
    for(int k=0;k<12;k++){
        freq[k]=111+9*l;assert(freq[k]%3==0&&freq[k]%9!=0);
        l=l*2%37;
    }
    for(int i=0;i<4;i++){
        int v=1<<i;
        for(int h=0;h<9;h++){
            pt[i][h]=v;v=v*16%37;
        }
        assert(v==(1<<i));
        for(int a:{-3,-1,1,3})for(int b:{-3,-1,1,3})for(int c:{-3,-1,1,3}){
            bool same=a==b&&b==c;
            for(int d=0;d<(same?1:3);d++){
                Col z{};z.p={a,b,c};z.d=d;
                for(int h=0;h<9;h++)for(int t=0;t<3;t++){
                    int s=z.p[(t+9-h%3*d)%3];z.left[t]+=s;
                    for(int k=0;k<12;k++){
                        int j=(freq[k]*(37*t+75*pt[i][h]))%333;
                        z.X[k]+=s*cs[j];z.Y[k]+=s*cs[(j+111)%333];
                    }
                }
                options[i][a+b+c+9].push_back(z);
            }
        }
    }
}
struct C{
    Tri s,base;
    int u[12]{},v[12]{};
    void input(){
        for(auto& j:s)cin>>j;
        for(auto& j:base)cin>>j;
        for(int k=0;k<12;k++)for(int t=0;t<3;t++){
            int j=37*freq[k]*t%333;
            u[k]+=base[t]*cs[j];v[k]+=base[t]*cs[(j+111)%333];
        }
    }
};
struct Run{
    int id,idx;
    const C& z;
    Four vals;
    const Col* O[4]{};
    I total=0,psd=0,old=0;

    void test(bool shift){
        if(!shift)old++;
        total++;
        for(int k=0;k<12;k++){
            int x=z.u[k],y=z.v[k];
            for(auto t:O)x+=t->X[k],y+=t->Y[k];
            if(over(x,y))return;

        }
        psd++;
        array<int,111> word{};
        for(int t=0;t<3;t++)word[37*t]=z.base[t];
        for(int i=0;i<4;i++)for(int h=0;h<9;h++)for(int t=0;t<3;t++){
            int r=(t+h*O[i]->d)%3;
            word[(37*r+75*pt[i][h])%111]=O[i]->p[t];
        }
        cout<<id<<" "<<idx<<" ";
        for(int r:word){assert(r%2);cout<<(r+3)/2;}
        cout<<"\n";
    }
    void build(int j,Tri need,bool shift){
        if(j==4){if(need==Tri{})test(shift);return;}
        for(auto& x:options[j][vals[j]+9]){
            if(!shift&&x.d&&(x.p>Tri{x.p[1],x.p[2],x.p[0]}||x.p>Tri{x.p[2],x.p[0],x.p[1]}))continue;
            O[j]=&x;
            Tri n=need;
            for(int i=0;i<3;i++)n[i]-=x.left[i];
            if(!j||j==3|| (abs(n[0])<=27*(3-j)&&abs(n[1])<=27*(3-j)&&abs(n[2])<=27*(3-j)))
                build(j+1,n,shift||x.d);
        }
    }
    void go(){
        Tri n=z.s;for(int i=0;i<3;i++)n[i]-=z.base[i];build(0,n,false);
        assert(total>=psd);
    }
};
int main(){
    int d;cin>>d;assert(d==25846028);for(int&i:cs)cin>>i;init();
    Four w[11];for(auto&v:w)for(int&i:v)cin>>i;
    C h[8];for(auto&x:h)x.input();
    assert(cin);
    I all=0,constant=0,good=0;
    for(int i=0;i<11;i++)for(int t=0;t<8;t++){
        Run a{i,t,h[t],w[i]};a.go();
        all+=a.total;constant+=a.old;good+=a.psd;
    }
    assert(all==921955&&constant==4475&&good==27033);
}
