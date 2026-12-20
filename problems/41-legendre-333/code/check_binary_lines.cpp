// Independent single-line test in F2[X]/Phi_37 and by row transforms.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <ctime>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using I=int64_t;
constexpr U phi=(U(1)<<37)-1, size1=phi/2;
void need(bool v){if(!v){cerr<<"independent row check failed\n";exit(2);}}
U xt(U u){return (u<<1)^((0-(u>>35))&phi);}
U product(U x,U y){
    U a=0;
    while(y){if(y&1)a^=x;y>>=1;x=xt(x);}
    return a;
}
U raised(U a,U u){
    U ret=1;
    while(u){if(u&1)ret=product(ret,a);u>>=1;a=product(a,a);}
    return ret;
}
struct Vector{
    I x,y;
    Vector operator+(Vector b)const{return {x+b.x,y+b.y};}
    Vector operator-(Vector b)const{return {x-b.x,y-b.y};}
    Vector operator*(I k)const{return {x*k,y*k};}
    Vector prod(Vector b) const{
        return {(3*x*b.x-y*b.y)/3000000,(x*b.y+y*b.x)/1000000};
    }
    bool bad()const{return 3*x*x+y*y>3*I(25847000)*25847000;}
};
using Nine=array<U,9>;
int C[333];
Vector root(int j){
    return {C[j%333],C[(j+111)%333]-C[(j+222)%333]};
}
Vector F9[9][9],lookup[19][5][256];
// Binary digits are packed in increasing order of the 37-coordinate.
Vector freq(int k,U word){
    Vector v{};
    for(int t=0;t<5;t++)v=v+lookup[k][t][word>>(8*t)&255];
    return v;
}
bool good[669],least[512];
void init(){
    int cut;need(bool(cin>>cut)&&cut==25846028);
    for(int& v:C)need(bool(cin>>v));
    for(int u=-17;u<=17;u+=2)for(int v=-17;v<=17;v+=2){
        int w=1-u-v,t=u*u+v*v+w*w;
        if(t<=443)good[668-(3*t-1)/2]=true;
    }
    for(int r=0;r<9;r++)for(int f=0;f<9;f++)F9[f][r]=root(37*f*r);
    for(int k=1;k<=18;k++)for(int j=0;j<37;j++)
        for(int b=0;b<256;b++)lookup[k][j/8][b]=lookup[k][j/8][b]+root(9*k*j)*(1-2*(b>>(j%8)&1));
    for(int t=0;t<512;t++){
        int m=512;
        for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            int s=0;
            for(int j=0;j<9;j++)if(t>>j&1)s|=1<<((j+3*(a+b*j))%9);
            m=min(m,s);
        }
        least[t]=m==t;
    }
    need(raised(77,size1)==1);
    for(int p:{3,5,7,13,19,37,73,109})need(raised(77,size1/p)!=1);
}
struct Tester{
    int h;
    Nine words{};
    U transform[6][64][9]{},next[6][64]{};
    I weights[9]{};
    U orbit=0,population=0,passed=0,valid=0,possible=0,retained=0;
    void map(){
        // The coefficient in the even representative at j is the
        // field trace of lambda^r X^(-j) times the scalar.
        U lambda=raised(77,size1/h);
        need(raised(lambda,h)==1&&raised(lambda,h/3)!=1);
        for(int p=0;p<6;p++)for(int t=0;t<64;t++){
            U c=U(t)<<(6*p);
            next[p][t]=product(c,77);
            for(int r=0;r<h;r++,c=product(c,lambda)){
                U v=0;
                for(int j=36;j>=0;j--){
                    c=xt(c);
                    v=(v<<1)+__builtin_parityll(c>>1);
                }
                transform[p][t][r]=v;
            }
        }
    }
    bool ninth(int v){
        int w[9],a[3]{};
        for(int j=0;j<9;j++){
            w[j]=int(weights[j])*(1-2*(v>>j&1));
            a[j%3]+=w[j];
        }
        need(a[0]+a[1]+a[2]==1);
        int p=(3*(a[0]*a[0]+a[1]*a[1]+a[2]*a[2])-1)/2;
        if(p>668||!good[p])return false;
        valid++;
        for(int f:{4,2,1}){
            Vector z{};
            for(int j=0;j<9;j++)z=z+F9[f][j]*w[j];
            if(z.bad())return false;
        }
        possible++;return true;
    }
    static int odd(int v,int j){return 1-2*(v>>j&1);}
    void filter(U k){
        int norm=0,S=0;
        for(int j=0;j<9;j++){
            int t=int(37-2*__builtin_popcountll(words[j]));
            weights[j]=t;
            norm+=t*t;
            S+=t;
        }
        if(norm>585)return;
        passed++;
        int left[16]{},right[32]{},masks[512],n=0;
        unsigned table[97]{};
        // A subset of four entries of norm at most 585
        // has sum of absolute values at most 48.
        for(int i=0;i<16;i++){
            if(i)left[i]=left[i&(i-1)]+weights[__builtin_ctz(i)];
            table[left[i]+48]|=1U<<i;
        }
        for(int i=0;i<32;i++){
            if(i)right[i]=right[i&(i-1)]+weights[4+__builtin_ctz(i)];
            int want=(S-1)/2-right[i];
            if(abs(want)>48)continue;
            for(unsigned b=table[want+48];b;b&=b-1){
                int y=__builtin_ctz(b)+16*i;
                if(h==3&&!least[y])continue;
                if(ninth(y))masks[n++]=y;
            }
        }
        for(int k37=18;k37>=1&&n;k37--){
            Vector w[9];
            for(int j=0;j<h;j++)w[j]=freq(k37,words[j]);
            if(h==3)for(int j=3;j<9;j++)w[j]=w[j%3];
            for(int f:{8,2,5,4,7,1,0,3,6}){
                int count=0;
                Vector v[9];
                for(int j=0;j<9;j++)v[j]=F9[f][j].prod(w[j]);
                for(int i=0;i<n;i++){
                    Vector value{};
                    for(int j=0;j<9;j++)value=value+v[j]*odd(masks[i],j);
                    if(!value.bad())masks[count++]=masks[i];
                }
                n=count;
                if(!n)break;
            }
        }
        for(int i=0;i<n;i++){
            retained++;
            cout<<"hit "<<h<<" "<<k<<" "<<masks[i]<<" ";
            for(int j=0;j<333;j++)
                cout<<(((words[j%9]>>(j%37))^(masks[i]>>(j%9)))&1?'-':'+');
            cout<<'\n';
        }
    }
    void search(int a,int b){
        map();
        need(a>=0&&a<b&&U(b)<=size1/(37*h));
        U c=raised(77,a);
        for(int k=a;k<b;k++){
            U t=U(k)*37*h,w=t;
            int s=0;
            do{w=(w>>1)|((w&1)<<35);s++;}while(w>t);
            if(w==t){
                orbit++;population+=s;
                for(int j=0;j<h;j++){
                    U x=0;
                    for(int i=0;i<6;i++)x^=transform[i][c>>(6*i)&63][j];
                    words[j]=x;
                }
                if(h==3)for(int j=3;j<9;j++)words[j]=words[j%3];
                filter(k);
            }
            U y=0;
            for(int i=0;i<6;i++)y^=next[i][c>>(6*i)&63];
            c=y;
        }
        need(c==raised(77,b));
        cout<<"audit "<<h<<" "<<a<<" "<<b<<" "<<population<<" "<<orbit<<" "<<passed<<" "<<valid<<" "<<possible<<" "<<retained<<endl;
    }
};
int main(){
    init();
    int h,a,b;
    while(cin>>h>>a>>b){
        need(h==3||h==9);
        Tester v{};v.h=h;
        auto t=clock();v.search(a,b);
        cerr<<"time "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
