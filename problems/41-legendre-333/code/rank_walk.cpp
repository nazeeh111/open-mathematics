// Short vectors in an Eisenstein congruence class. The affine term is
// deliberately rounded independently of the Gram-Schmidt coefficients.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using I=int64_t;
using V=array<int,36>;
using D=array<int,6>;
constexpr int S=65536;
static void need(bool ok){if(!ok){cerr<<"lattice check failed\n";exit(2);}}
static I floorDiv(I a){return a<0?-1-((-1-a)/S):a/S;}
static int code(int a,int b){return (a+2)*5+b+2;}
static int first(I x){return int(floorDiv(-x+S/2));}
static int norm(int x,int y){return x*x-x*y+y*y;}
static I key(D t){
    I z=0;
    for(int x:t){need(abs(x)<=30);z=z*61+x+30;}
    return z;
}
struct Move{int index[18],recode[18][25];};
static int image(int a,int b,int j,int k,int e){
    // Coordinates of e(a omega^j + b omega^k).
    int x[3]{};x[j%3]+=e*a;x[k%3]+=e*b;return code(x[0]-x[2],x[1]-x[2]);
}
static vector<Move> moves;
static void group(int tag,D center){
    for(int k=0;k<12;k++)for(int l=0;l<9;l++){
        int h=(1<<k)%9;bool ok=true;
        Move v{};
        for(int t=0;t<3;t++){
            int a=(h*t+l)%9,b=(h*(t+3)+l)%9,r=a%3;
            if(image(center[2*t],center[2*t+1],a/3,b/3,1)!=code(center[2*r],center[2*r+1]))ok=false;
            for(int i=0;i<6;i++){
                int f=(i+k)%12,z=6*r+f%6;
                v.index[z]=6*t+i;
                int sign=tag==0&&f>=6?-1:1;
                for(int j=0;j<25;j++)v.recode[z][j]=image(j/5-2,j%5-2,a/3,b/3,sign);
            }
        }
        if(ok)moves.push_back(v);
    }
}
static bool canonical(const int* row){
    for(const auto& op:moves){
        for(int j=0;j<18;j++){
            int t=op.recode[j][row[op.index[j]]];
            if(t<row[j])return false;
            if(t>row[j])break;
        }
    }
    return true;
}
struct Walk{
    int tag,cap;
    D center{};
    V basis[36],shift;
    I h[36],mu[36][36]{},alpha[36],nodes=0,leaves=0,inside=0,legal=0,small=0,tight=0,kept=0;
    int coeff[36]{};
    unordered_set<I> short9;
    void vector_test(){
        ++leaves;
        V v=shift;
        for(int i=0;i<36;i++)if(coeff[i]){
            for(int j=0;j<36;j++)v[j]+=coeff[i]*basis[i][j];
        }
        int q=0,lo=0,a[18];D s{};
        for(int i=0;i<18;i++){
            int x=v[i],y=v[i+18];
            need(abs(x)<=20000&&abs(y)<=20000);
            int t=norm(x,y);
            if(t>cap-q)return;
            q+=t;
            if(t>4||(tag>=4&&t>1))lo=1000;
            a[i]=code(x,y);
            lo+=tag>=4?2*t:t<=1?t:2;
            s[2*(i/6)]+=x;s[2*(i/6)+1]+=y;
        }
        ++inside;
        if(lo>27||(!tag&&!q))return;
        ++legal;
        if(tag){
            if(tag>=4)for(int& j:s)j*=2;
            if(!short9.count(key(s)))return;
        }
        ++small;
        if(tag>0&&tag<=3){
            // The other squared length must be at least 27, so the
            // total weight must be at least ceil((27+q)/2). This
            // check is left to the reconstruction.
        }
        ++tight;
        if(!canonical(a))return;
        ++kept;
        cout<<q<<" ";for(int z:a)cout<<char('a'+z);cout<<"\n";
    }
    void visit(int j,I budget,I err){
        if(j<0){vector_test();return;}
        ++nodes;
        I z=alpha[j];
        for(int k=j+1;k<36;k++)z+=coeff[k]*mu[k][j];
        need(abs(z)<(I(1)<<35));
        int m=first(z);
        for(int sign:{1,-1}){
            int x=sign==1?m:m-1;
            for(;;x+=sign){
                I r=max(I(0),abs(z+I(S)*x)-err);
                if(r>20*S)break;
                I charge=(r*r*h[j])>>32;
                if(charge>budget)break;
                need(abs(x)<10000);
                coeff[j]=x;
                visit(j-1,budget-charge,err+abs(x));
            }
        }
    }
    void run(){
        need(bool(cin>>tag>>cap)&&tag>=0&&tag<=6&&cap<=28);
        for(int& t:center)need(bool(cin>>t));
        for(int i=0;i<36;i++){
            for(auto& x:basis[i])need(bool(cin>>x)&&abs(x)<=20);
            need(bool(cin>>h[i])&&h[i]>S&&h[i]<=64*S);
            for(int j=0;j<i;j++)need(bool(cin>>mu[i][j])&&abs(mu[i][j])<=S);
        }
        for(int& x:shift)need(bool(cin>>x));
        for(I& x:alpha)need(bool(cin>>x)&&abs(x)<=100*S);
        int n;need(bool(cin>>n));
        for(int j=0;j<n;j++){D w;for(int& x:w)need(bool(cin>>x));short9.insert(key(w));}
        group(tag,center);
        need(!moves.empty());
        visit(35,2*cap*S,1);
        cout<<"done "<<tag<<" "<<cap<<" "<<moves.size()<<" "<<nodes<<" "<<leaves<<" "<<inside<<" "<<legal
            <<" "<<small<<" "<<tight<<" "<<kept<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Walk w;w.run();
}
