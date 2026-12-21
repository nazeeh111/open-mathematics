// Affine orbit representatives for four sign row weights.
// Center additively, read the nonzero positions in order of powers of two,
// and use the last six bits to impose the first moment.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U J=(U(1)<<37)-1,L=J>>1;
static int cos333[333],c[18][18],power2[36],rev[64],letter[37];
static int lo,hi;
static int allowed[20];
static U found[20],mass[20],pass[20],cases;
static vector<U> rows;
static inline int count(U x){return __builtin_popcountll(x);}
static void need(bool t){if(!t)abort();}
static void ready(){
    int q;need(bool(cin>>q)&&q==25846028);
    for(int&v:cos333)need(bool(cin>>v));
    for(int i=0,j=1;i<36;i++,j=j*2%37)power2[i]=j;
    for(int i=0;i<18;i++)for(int j=0;j<18;j++)c[i][j]=cos333[9*((j+1)*(i+1)%37)];
    for(int i=0;i<64;i++)for(int j=0;j<6;j++)rev[i]|=(i>>j&1)<<(5-j);
    allowed[18]=19;
    allowed[16]=allowed[13]=18;
    allowed[12]=17;
}
static void filter(U f,int k,int orbit){
    found[k]++;mass[k]+=orbit;
    int v[18];
    for(int j=1;j<=18;j++)v[j-1]=count(f&((f<<j)|(f>>(37-j))));
    for(int i=0;i<18;i++){
        int w=0;
        for(int j=0;j<18;j++)w+=c[i][j]*v[j];
        if(2*w>(allowed[k]-k)*1000000+k*(k-1))return;
    }
    pass[k]++;
    rows.push_back(f);
}
static inline void last(U x,int wt,int r,U f){
    cases++;
    for(;r<64;r+=37){
        int w=wt+count(r);
        if(w<11||w>18||(!allowed[w]&&!allowed[w+1]))continue;
        U y=(x<<6)|rev[r],z=y;
        int t=0;
        do{
            z=((z<<1)&L)|(z>>35);
            if(z<y)break;
            t++;
        }while(z!=y);
        if(z!=y)continue;
        U v=f;
        for(int i=0;i<6;i++)if(r>>i&1)v|=U(1)<<power2[i];
        if(allowed[w])filter(v,w,t);
        if(allowed[w+1])filter(v|1,w+1,t);
    }
}
static void search(int n,int p,U x,int w,int r,U f){
    if(n==12&&(int(x)<lo||int(x)>=hi))return;
    if(n==30){last(x,w,r,f);return;}
    int k=power2[n+6];
    int b=letter[n-p];
    if(!b){
        letter[n]=0;
        search(n+1,p,x<<1,w,r,f);
    }
    if(w<18){
        letter[n]=1;
        search(n+1,b?p:n+1,(x<<1)|1,w+1,r>=k?r-k:r+37-k,f|(U(1)<<k));
    }
}
int main(int argc,char**argv){
    need(argc==2);ready();
    while(cin>>lo>>hi){
        need(0<=lo&&lo<hi&&hi<=2048);
        auto tm=clock();
        rows.clear();cases=0;
        fill(found,found+20,0);fill(mass,mass+20,0);fill(pass,pass+20,0);
        search(1,1,0,0,0,0);
        ofstream out(argv[1],ios::binary|ios::trunc);
        for(U x:rows){
            char b[5];
            for(int j=0;j<5;j++)b[j]=char(x>>(8*j));
            out.write(b,5);
        }
        out.close();need(bool(out));
        cout<<"block "<<lo<<" "<<hi<<" "<<cases;
        for(int k:{12,13,16,18})cout<<" "<<found[k]<<" "<<mass[k]<<" "<<pass[k];
        cout<<endl;
        cerr<<lo<<" "<<hi<<" "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
