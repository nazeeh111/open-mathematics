// Projected templates on quadratic classes. Exact division by 3,
// a ternary nullspace problem, then masked integer correlations.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
using U=uint64_t;
using K=array<int,2>;
constexpr U MASK=(U(1)<<37)-1;
constexpr int M=19683;
using Signs=array<array<int,37>,2>;
using Phases=Signs;
void test(bool b){if(!b){cerr<<"inconsistent columns\n";exit(2);}}
inline int red(int a){return (a%3+3)%3;}
K omega[3]={{1,0},{0,1},{-1,-1}},cross[3][3];
int idx[2][37],Q[37],res[9],N=0;
int C[2],B[19],slot[37];
Signs eps{};
struct Digits{
    U p=0,q=0;
    inline Digits shift(Digits o)const{
        U z=MASK^(p|q),v=MASK^(o.p|o.q);
        return {(z&o.p)|(p&v)|(q&o.q),(z&o.q)|(q&v)|(p&o.p)};
    }
    inline int get(int d)const{return ((p>>d)&1)+2*((q>>d)&1);}
};
struct Pair{
    Digits a,b;
    Pair shift(Pair x)const{return {a.shift(x.a),b.shift(x.b)};}
};
struct Row{int val[27]{};};
struct Matrix{Row r[18];};
inline void plusk(K&v,int c,K x){v[0]+=c*x[0];v[1]+=c*x[1];}
void start(int m,int s){
    C[0]=m?2:-1;C[1]=m?-1:2;
    for(int a=1;a<37;a++)Q[a*a%37]=1;
    for(int i=0,x=1;i<9;i++,x=x*4%37){
        int d=min(x,37-x);test(Q[d]);
        res[i]=d;slot[d]=i;
    }
    N=0;
    for(int t=0;t<2;t++)for(int j=1;j<=18;j++){
        int u=t?Q[j]:Q[j]?1:s;
        eps[t][37-j]=eps[t][j]=u;
        idx[t][37-j]=idx[t][j]=u?N++:-1;
    }
    test(N==27);
    for(int a=0;a<3;a++)for(int b=0;b<3;b++){
        int u=omega[a][0]-omega[red(-b)][0],v=omega[a][1]-omega[red(-b)][1];
        test((u-2*v)%3==0&&(2*u-v)%3==0);
        cross[a][b]={(u-2*v)/3,(2*u-v)/3};
        test(red(cross[a][b][0]+cross[a][b][1])==red(a+b));
    }
    for(int d=1;d<=18;d++){
        B[d]=0;
        for(auto x:eps)for(int j=0;j<37;j++)B[d]+=x[j]*x[(j+d)%37];
    }
}
struct Encoding{
    U pos[19][2]{},neg[19][2]{};
    K goal[19][3][3]{};
    Matrix mat{};
    Phases phase{};
} Z;
bool least(int n){
    int x=n;
    for(int j=0;j<8;j++){x=x/3+x%3*(M/3);if(x<n)return false;}
    return true;
}
void prepare(int n){
    Z=Encoding();
    auto& a=Z.phase;
    for(int k=0;k<9;k++){a[1][37-res[k]]=a[1][res[k]]=red(-n);n/=3;}
    for(int d=1;d<=18;d++){
        int b=a[1][d],s=red(-B[d]+C[1]*eps[1][d]*b);
        a[0][d]=a[0][37-d]=red(-s*C[0]*eps[0][d]);
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            K v{};
            plusk(v,C[0]*eps[0][d],cross[i][red(-a[0][d]-i)]);
            plusk(v,C[1]*eps[1][d],cross[j][red(-a[1][d]-j)]);
            int r=B[d]-2*v[0]+v[1],t=B[d]+v[0]-2*v[1];
            test(r%3==0&&t%3==0);
            Z.goal[d][i][j]={r/3,t/3};
        }
        auto& H=Z.mat.r[d-1];
        for(int t=0;t<2;t++){
            for(int j=0;j<37;j++){
                int k=(j+d)%37,w=eps[t][j]*eps[t][k];
                if(!w)continue;
                if(w>0)Z.pos[d][t]|=U(1)<<j;else Z.neg[d][t]|=U(1)<<j;
                H.val[idx[t][k]]+=w*(k<=18?1:-1);
                H.val[idx[t][j]]-=w*(j<=18?1:-1);
            }
            if(!eps[t][d])continue;
            int u=a[t][d],c=C[t]*eps[t][d];
            int e=c*cross[(u+1)%3][(u+2)%3][1];
            test(!cross[u][u][1]&&red(e+c*cross[(u+2)%3][(u+1)%3][1])==0);
            H.val[idx[t][d]]+=e;
        }
        for(int&x:H.val)x=red(x);
    }
}
vector<Row> kernel(){
    Matrix M0=Z.mat;
    int piv[27],r=0;
    vector<int> freecol;
    for(int j=0;j<27;j++){
        int i=r;
        while(i<18&&!M0.r[i].val[j])++i;
        if(i==18){freecol.push_back(j);continue;}
        piv[r]=j;swap(M0.r[i],M0.r[r]);
        Row &a=M0.r[r];
        if(a.val[j]==2)for(int&x:a.val)x=(3-x)%3;
        for(int k=0;k<18;k++)if(k!=r&&M0.r[k].val[j]){
            Row &b=M0.r[k];int u=3-b.val[j];
            for(int h=j;h<27;h++)b.val[h]=(b.val[h]+u*a.val[h])%3;
        }
        ++r;
    }
    vector<Row> out;
    for(int j:freecol){
        Row b;b.val[j]=1;
        for(int k=0;k<r;k++)b.val[piv[k]]=red(-M0.r[k].val[j]);
        for(auto& u:Z.mat.r)test(inner_product(u.val,u.val+27,b.val,0)%3==0);
        out.push_back(b);
    }
    return out;
}
inline U left(U x,int d){return ((x>>d)|(x<<(37-d)))&MASK;}
int number(U P,U N,U bits){return __builtin_popcountll(P&bits)-__builtin_popcountll(N&bits);}
int score(int t,Digits u,int d,bool next){
    U x=left(u.p,d),y=left(u.q,d);
    U a=next?MASK^(u.p|u.q):u.p;
    U b=next?u.p:u.q;
    return number(Z.pos[d][t],Z.neg[d][t],~((a^x)|(b^y)));
}
bool checklag(Pair v,int d){
    K g=Z.goal[d][v.a.get(d)][v.b.get(d)];
    return score(0,v.a,d,false)+score(1,v.b,d,false)==g[0]
        && score(0,v.a,d,true)+score(1,v.b,d,true)==g[1];
}
K exact(Pair v,int d){
    K h{};
    for(int t=0;t<2;t++){
        auto u=t?v.b:v.a;
        for(int j=1;j<37;j++){
            int k=(j+d)%37;
            if(k)plusk(h,eps[t][j]*eps[t][k],omega[red(u.get(k)-u.get(j))]);
        }
        plusk(h,C[t]*eps[t][d],cross[u.get(d)][u.get(37-d)]);
    }
    return h;
}
Pair pack(const Phases& v){
    Pair r;
    for(int t=0;t<2;t++){
        auto& u=t?r.b:r.a;
        for(int j=1;j<37;j++){
            if(v[t][j]==1)u.p|=U(1)<<j;
            if(v[t][j]==2)u.q|=U(1)<<j;
        }
    }
    return r;
}
U count0[19]{},nullity[28]{};
Pair vectors[27];
int key;
void evaluate(Pair v){
    ++count0[0];
    for(int d=1;d<=18;d++){
        if(!checklag(v,d))return;
        ++count0[d];
    }
    for(int d=1;d<=36;d++)test(exact(v,d)==K{});
    cout<<"success "<<key<<" "<<v.a.p<<" "<<v.a.q<<" "<<v.b.p<<" "<<v.b.q<<endl;
}
void generate(int k,Pair v){
    while(k){
        k--;
        generate(k,v);
        v=v.shift(vectors[k]);
        generate(k,v);
        v=v.shift(vectors[k]);
    }
    evaluate(v);
}
void run(){
    auto rows=kernel();
    ++nullity[rows.size()];
    Pair base=pack(Z.phase);
    Pair ctrl=base;
    for(int k=0;k<int(rows.size());k++){
        Phases v{};
        for(int t=0;t<2;t++)for(int j=1;j<=18;j++)if(eps[t][j]){
            int a=rows[k].val[idx[t][j]];
            v[t][j]=a;v[t][37-j]=red(-a);
        }
        vectors[k]=pack(v);
        ctrl=ctrl.shift(vectors[k]);
    }
    for(Pair p:{base,ctrl}){
        for(int d=1;d<=18;d++){
            K z=exact(p,d);
            test(!red(z[0])&&!red(z[1]));
            test(checklag(p,d)==(z==K{}));
        }
    }
    generate(int(rows.size()),base);
}
int main(int argc,char**argv){
    test(argc==5);
    int m=atoi(argv[1]),s=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);
    test(abs(s)==1&&(m==0||m==1)&&lo>=0&&lo<hi&&hi<=M);
    start(m,s);
    for(key=lo;key<hi;key++)if(least(key)){prepare(key);run();}
    U u=1,t=0;
    for(int i=0;i<28;i++,u*=3)t+=nullity[i]*u;
    test(t==count0[0]);
    cout<<"cases "<<m<<" "<<s<<" "<<lo<<" "<<hi;
    for(int i=9;i<=13;i++)cout<<" "<<nullity[i];
    for(auto v:count0)cout<<" "<<v;
    cout<<endl;
}
