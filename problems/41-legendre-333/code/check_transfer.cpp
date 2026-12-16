// Independent final test of nonconstant change patterns. Reconstruct
// a necessary value at each mixed frequency via two linear equations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <ctime>
using namespace std;
using Row=array<int,3>;
using A=array<Row,3>;
using U=uint64_t;
static void need(bool b){if(!b){cerr<<"internal test failed\n";exit(2);}}
static int red(int a,int p){return (a%p+p)%p;}
static int tri(int a){return red(a,3);}
static int idx(int h,int r,int e){return 9*h+3*r+e;}
struct Kind{
    int d[3][3]{};
    int t[3]{};   // zero iff that position is constant through the orbit
    bool ready=false;
};
static Kind out[81];
static void record(A a){
    Kind w;
    int value=0,n=0,vec[3];
    for(int j=0;j<3;j++){
        int f[3];
        for(int t=0;t<3;t++){
            int b=w.d[j][t]=a[(j+1)%3][t]-a[j][t];
            need(b%6==0);f[t]=b/6;
            if(b)w.t[t]=a[0][t];
        }
        vec[j]=tri(f[1]-f[2]);n=3*n+vec[j];
    }
    int r=0,e=0;
    const int names[]={0,5,7,11,15,19,21,13,26};
    while(value<9&&names[value]!=n)++value;
    need(0<value&&value<9);
    if(value<7){
        r=find(w.t,w.t+3,0)-w.t;need(r<3);
    }else{
        r=tri(w.d[0][0]/6*vec[0]);e=tri((w.d[1][0]-w.d[0][0])/6);
        need(e);
    }
    int id=idx(value,r,e);
    need(!out[id].ready);
    w.ready=true;out[id]=w;
}
static void init(){
    for(int i=0;i<3;i++)for(int b=1;b<7;b++){
        A a{};
        for(int k=0;k<3;k++){
            a[k][i]=1;
            a[k][(i+1)%3]=(b>>k&1)?3:-3;
            a[k][(i+2)%3]=-a[k][(i+1)%3];
        }
        record(a);
    }
    for(int c:{3,-3}){
        Row q={0,1,2};
        do{
            A a{};
            for(int k=0;k<3;k++){
                a[k].fill(c);
                a[k][q[k]]=-c;
            }
            record(a);
        }while(next_permutation(q.begin(),q.end()));
    }
}
struct Item {
    int i,pattern;
};
struct Effect {int x[36],y[36];};
template<int p,int w,int z>
struct Field {
    int inv[p],power[37],t[3],ex[36],real[37],imag[37];
    Effect acc[12][81];
    static inline int mul(int a,int b){return int(uint64_t(a)*uint64_t(b)%p);}
    static inline int plus(int a,int b){int c=a+b;return c>=p?c-p:c;}
    static inline int minus(int a,int b){return a>=b?a-b:p-(b-a);}
    static inline int center(int a){return a>p/2?a-p:a;}
    void prepare(){
        for(int i=2;i*i<=p;i++)need(p%i);
        inv[1]=1;
        for(int j=2;j<p;j++){
            inv[j]=p-mul(p/j,inv[p%j]);need(mul(inv[j],j)==1);
        }
        t[0]=1;t[1]=w;t[2]=mul(w,w);
        need(w!=1&&mul(w,t[2])==1);
        power[0]=1;
        for(int i=1;i<37;i++){
            power[i]=mul(z,power[i-1]);need(power[i]!=1);
        }
        need(mul(z,power[36])==1);
        for(int i=0,r=1;i<36;i++,r=2*r%37)ex[i]=r;
        for(int i=0;i<12;i++)for(int k=0;k<81;k++)if(out[k].ready){
           Effect a{};
           for(int s=0;s<36;s++){
             int v=0,u=0;
             for(int j=0;j<3;j++)for(int h=0;h<3;h++){
                int q=ex[s]*ex[i+12*j]%37;
                v+=out[k].d[j][h]*mul(t[h],power[q]);
                u+=out[k].d[j][h]*mul(t[(3-h)%3],power[37-q]);
             }
             a.x[s]=red(v,p);a.y[s]=red(u,p);
           }
           acc[i][k]=a;
        }
        for(int i=1;i<37;i++){
            real[i]=mul(minus(power[37-i],1),inv[37]);
            imag[i]=mul(minus(power[i],1),inv[37]);
        }
    }
    int test(const Item* a,int k){
        Effect f{};
        for(int q=0;q<k;q++){
            const Effect& b=acc[a[q].i][a[q].pattern];
            for(int j=0;j<36;j++){
                f.x[j]+=b.x[j];f.y[j]+=b.y[j];
            }
        }
        int X[36],Y[36];
        for(int j=0;j<12;j++){
            // The forward frequency step is *10, inverse to *26.
            int u=f.x[j]%p,v=f.y[j]%p;
            int U=minus(0,f.x[j+12]%p),V=minus(0,f.y[j+12]%p);
            int det=minus(mul(v,U),mul(u,V));
            if(!det)return -1;
            int x=X[j]=mul(mul(u,U),mul(minus(V,v),inv[det]));
            int y=Y[j]=mul(mul(v,V),mul(minus(u,U),inv[det]));
            X[j+24]=plus(x,u);X[j+12]=plus(x,U);
            Y[j+24]=plus(y,v);Y[j+12]=plus(y,V);
        }
        // Differences from j=0 of the two integer column differences.
        auto dif=[&](int d,Row& v){
            uint64_t A=0,B=0;
            for(int j=0;j<36;j++){
                int r=ex[(j+d)%36];
                A+=uint64_t(real[r])*X[j];
                B+=uint64_t(imag[r])*Y[j];
            }
            v[2]=0;
            v[1]=center(mul(minus(A%p,B%p),inv[minus(w,t[2])]));
            v[0]=center(minus(A%p,mul(w,red(v[1],p))));
            for(int i=0;i<2;i++)if(abs(v[i])>12||v[i]%2)return false;
            return true;
        };
        Row differences[12];
        int incident[3]={-1,-1,-1},anchor[3]={};
        for(int j=0;j<k;j++){
            auto& d=differences[a[j].i];
            if(!dif(a[j].i,d))return 0;
            auto& b=out[a[j].pattern];
            for(int l=0;l<3;l++){
                int r=(l+1)%3;
                if(!b.t[l]||!b.t[r])continue;
                int c=b.t[l]-b.t[r]-d[l]+d[r];
                if(c%2||abs(c)>6)return 0;
                if(incident[l]>=0&&anchor[l]!=c)return 0;
                incident[l]=j;anchor[l]=c;
            }
        }
        need((incident[0]>=0)+(incident[1]>=0)+(incident[2]>=0)>=2);
        if(!tri(anchor[0])&&!tri(anchor[1])&&!tri(anchor[2]))return 1;
        return 2;
    }
};
static Field<65269,64826,60537> f0;
static Field<64381,31637,56094> f1;
static U stats[12];
static void visit(U key,int q){
    Item v[12];
    int k=0,r=0;
    for(int i=0;i<12;i++){
        int z=int(key>>(4*i))&15;
        if(z){v[k++]={i,z};r+=z>=7;}
    }
    need(k>0&&k<=7&&r<=6);
    int u[12]={},q0=q;
    for(int i=1;i<k;i++)u[i]=q%3,q/=3;
    for(int i=0;i<k;i++){
        int t=0;
        if(v[i].pattern>=7)t=q%3,q/=3;
        int h=v[i].pattern=idx(v[i].pattern,u[i],t);
        need(h<81&&out[h].ready);
    }
    need(!q);
    ++stats[0];
    int t=f0.test(v,k);
    if(t==-1){++stats[1];t=f1.test(v,k);}
    if(t==-1){cout<<"defer "<<key<<" "<<q0<<"\n";stats[2]++;}
    if(t==1)stats[3]++;
    if(t==2){stats[4]++;cout<<"extra "<<key<<" "<<q0<<"\n";}
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();
    f0.prepare();f1.prepare();
    U key;int n;
    while(cin>>key>>n){
        for(int j=0;j<n;j++){
            int q;need(bool(cin>>q));visit(key,q);
        }
    }
    need(cin.eof());
    cerr<<"terminal";for(int j=0;j<5;j++)cerr<<" "<<stats[j];cerr<<endl;
}
