// Ternary constraints for varying the phases on the fourth-power classes.
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <string>
#include <map>
#include <numeric>
using namespace std;
using U=uint64_t;
using I=long long;
constexpr int N=27,P=18;
constexpr U MASK=(U(1)<<37)-1;
int power3[19],d[P],cls[37],c[2]={2,-1};
void chk(bool ok){if(!ok){cerr<<"failed condition\n";exit(2);}}
int r3(int x){return (x%3+3)%3;}
struct Slot{
    int r,j,sign,g,h,y=-1,t=-1,off=0,mul=0;
    int shift(int x)const{return off+(t<0?0:mul*(x/power3[t]%3));}
};
struct Eq{
    int co[N+1]{};
};
struct System{
    vector<Slot> terms;
    int e[2][37]{},h[2][37]{},id[2][37]{};
    int H[P]{},S[P]{},B[P]{},L[P][72]{};
    int nt=0,ny=0,n=0;
    void construct(string s){
        power3[0]=1;
        for(int j=1;j<=18;j++)power3[j]=3*power3[j-1];
        for(int j=0,x=1;j<36;j++,x=x*2%37){
            cls[x]=j%4;
            if(j%4<2)d[(j%4)*9+j/4]=x;
        }
        for(int r:{0,1})for(int j=1;j<37;j++){
            int k=s[4*r+cls[j]]-'a';
            e[r][j]=k<3?k-1:0;
            h[r][j]=k<3?0:((cls[j]+r)%2?1:-1);
        }
        for(int i=0;i<P;i++){
            int b=d[i],z=0;
            vector<int> pos,neg;
            for(int r:{0,1})for(int sign:{1,-1}){
                int j=(sign*b+37)%37,g=sign*c[r]*e[r][j],a=c[r]*h[r][j];
                if(!g&&!a)continue;
                id[r][j]=n;
                terms.push_back(Slot{r,j,sign,g,a});
                if(a)terms[n].y=ny++;
                else (r3(g)==1?pos:neg).push_back(n);
                n++;z+=g;S[i]+=a;
            }
            chk(!(z%3));
            B[i]=2*(z/3);
            for(int r:{0,1})for(int j=0;j<37;j++){
                int k=(j+b)%37;
                S[i]+=e[r][j]*e[r][k];
                B[i]+=2*(h[r][j]*e[r][k]-h[r][k]*e[r][j]);
            }
            if(pos.empty()&&neg.empty()){chk(!(S[i]%3));continue;}
            if(pos.size()==neg.size()){
                chk(pos.size()==1||pos.size()==2);
                for(int u=0;u<int(pos.size());u++){
                    auto &p=terms[pos[u]],&q=terms[neg[u]];
                    p.y=q.y=ny++;
                    if(pos.size()==2){
                        p.t=nt;p.mul=u?-1:1;
                        if(u)p.off=r3(-S[i]);
                    }else p.off=r3(-S[i]);
                }
                if(pos.size()==2)nt++;
            }else{
                auto& v=pos.empty()?neg:pos;
                chk(v.size()==3&&(pos.empty()||neg.empty()));
                for(int u:v)terms[u].y=ny;
                ny++;
                terms[v[1]].t=terms[v[2]].t=nt++;
                terms[v[1]].mul=1;terms[v[2]].mul=-1;
                terms[v[2]].off=r3(-S[i]*terms[v[2]].g);
            }
        }
        chk(n<=72&&nt<=18&&ny<=N);
        for(int i=0;i<P;i++)for(int k=0;k<n;k++){
            auto a=terms[k];
            int r=a.r,j=a.j;
            L[i][k]=a.sign*e[r][j]*(e[r][(j+37-d[i])%37]-e[r][(j+d[i])%37]);
            if(j==d[i]||j==37-d[i])L[i][k]+=a.h;
        }
    }
    void matrix(int x,Eq *a)const{
        for(int i=0;i<P;i++){
            auto &row=a[i].co;
            row[ny]=B[i];
            int g[N]{};
            for(int j=0;j<n;j++){
                auto &u=terms[j];
                int b=u.shift(x);
                row[u.y]+=L[i][j];row[ny]+=L[i][j]*b;
                if(u.j==d[i]||u.j==37-d[i]){
                    row[ny]-=u.g*b*b;
                    row[u.y]-=2*u.g*b;
                    g[u.y]+=u.g;
                }
            }
            for(int j=0;j<ny;j++){chk(!(g[j]%3));row[j]=r3(row[j]);}
            row[ny]=r3(row[ny]);
        }
    }
} model;
struct Space{
    int rank=0,piv[P]{},ny=0;
    int a[P][N+P]{};
    void eliminate(Eq *m,int size){
        ny=size;
        for(int i=0;i<P;i++){
            copy_n(m[i].co,ny,a[i]);a[i][ny+i]=1;
        }
        for(int j=0;j<ny;j++){
            int q=rank;
            while(q<P&&!a[q][j])q++;
            if(q==P)continue;
            swap(a[q],a[rank]);
            if(a[rank][j]==2)for(int&x:a[rank])x=(3-x)%3;
            for(int h=0;h<P;h++)if(h!=rank&&a[h][j]){
                int k=3-a[h][j];
                for(int r=j;r<ny+P;r++)a[h][r]=(a[h][r]+k*a[rank][r])%3;
            }
            piv[rank++]=j;
        }
    }
    int particular(const Eq *m,int *v)const{
        int code=0;
        for(int i=0;i<P;i++){
            int x=0;
            for(int j=0;j<P;j++)x+=a[i][ny+j]*m[j].co[ny];
            if(i<rank)v[piv[i]]=r3(-x);
            else code=code*3+r3(x);
        }
        return code;
    }
};
bool least(int n){
    int z=n;
    for(int j=0;j<8;j++){z=z/3+z%3*6561;if(z<n)return false;}
    return true;
}
struct Wrd{
    U f[2]{},g[2]{};
    int get(int r,int j)const{return ((f[r]>>j)&1)+2*((g[r]>>j)&1);}
    inline Wrd shift(const Wrd&b)const{
        Wrd c;
        for(int r:{0,1}){
            U u=f[r],v=g[r],x=b.f[r],y=b.g[r];
            c.f[r]=(u&~(x|y))|(x&~(u|v))|(v&y);
            c.g[r]=(v&~(x|y))|(y&~(u|v))|(u&x);
        }
        return c;
    }
    Wrd opp()const{Wrd c=*this;swap(c.f,c.g);return c;}
};
struct Pair{int x=0,y=0;};
constexpr Pair omega[3]={{1,0},{0,1},{-1,-1}};
Pair mul(Pair a,Pair b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x-a.y*b.y};}
Pair conj0(Pair a){return {a.x-a.y,-a.y};}
void add(Pair&x,Pair b){x.x+=b.x;x.y+=b.y;}
Pair letter(Wrd w,int r,int j){
    if(!j)return {c[r],0};
    int e=model.e[r][j],h=model.h[r][j];
    return mul({e+3*h,2*e},omega[w.get(r,j)]);
}
Pair literal(Wrd w,int l){
    Pair v;
    for(int r:{0,1})for(int j=0;j<37;j++)
        add(v,mul(conj0(letter(w,r,j)),letter(w,r,(j+l)%37)));
    return v;
}
using Vec=array<int,N>;
bool direct;
int agree[19][81][2];
U yes[2][19],no[2][19];
void setup(){
    for(int l=1;l<=18;l++){
        int total=0;
        for(int r:{0,1})for(int j=0;j<37;j++){
            int v=model.e[r][j]*model.e[r][(j+l)%37];
            if(v==1)yes[r][l]|=U(1)<<j;
            if(v==-1)no[r][l]|=U(1)<<j;
            total+=v;
        }
        for(int i=0;i<81;i++){
            Pair w;
            int key=i;
            for(int r:{0,1})for(int sign:{1,-1}){
                int j=(sign*l+37)%37;
                int u=key%3;key/=3;
                Pair delta=mul({1,2},omega[r3(sign*u)]);
                int g=sign*c[r]*model.e[r][j];
                add(w,{g*delta.x,g*delta.y});
            }
            chk(w.x%3==0&&w.y%3==0);
            int u=total-2*w.x/3+w.y/3,v=total+w.x/3-2*w.y/3;
            auto& g=agree[l][i];
            if(u%3||v%3)g[0]=g[1]=999;
            else {g[0]=u/3;g[1]=v/3;}
        }
    }
}
inline U rot(U x,int d){return ((x>>d)|(x<<(37-d)))&MASK;}
inline int tally(const Wrd&w,int l,bool plus){
    int a=0;
    for(int r:{0,1}){
        U x=w.f[r],y=w.g[r];
        U p=plus?~(x|y):x,q=plus?x:y;
        U good=~((p^rot(x,l))|(q^rot(y,l)));
        a+=__builtin_popcountll(good&yes[r][l])-__builtin_popcountll(good&no[r][l]);
    }
    return a;
}
inline bool fast(const Wrd&w,int l){
    int i=w.get(0,l)+3*w.get(0,37-l)+9*w.get(1,l)+27*w.get(1,37-l);
    auto& g=agree[l][i];
    return tally(w,l,false)==g[0]&&tally(w,l,true)==g[1];
}
bool exact(const Wrd&w,int l){
    auto v=literal(w,l);
    return !v.x&&!v.y;
}
void sample(Wrd w){
    for(int i=1;i<=18;i++){
        auto v=literal(w,i);
        chk(v.x%9==0&&v.y%9==0);
        if(!direct)chk(fast(w,i)==(!v.x&&!v.y));
    }
}
U steps[19]{},systems=0,feasible=0,dims[28]{};
int here;
inline void check(const Wrd&w){
    ++steps[0];
    for(int l=1;l<=18;l++){
        if(!(direct?exact(w,l):fast(w,l)))return;
        ++steps[l];
    }
    for(int l=1;l<=36;l++)chk(exact(w,l));
    cout<<"solution "<<here<<" "<<w.f[0]<<" "<<w.g[0]<<" "<<w.f[1]<<" "<<w.g[1]<<endl;
}
Wrd image(int key,const Vec&y,bool homogeneous=false){
    Wrd w;
    for(auto u:model.terms){
        int x=r3(u.sign*(y[u.y]+(homogeneous?0:u.shift(key))));
        if(x==1)w.f[u.r]|=U(1)<<u.j;
        if(x==2)w.g[u.r]|=U(1)<<u.j;
    }
    return w;
}
Wrd choices[27];
int nullspace(const Space&sp){
    int k=0;
    for(int j=0;j<sp.ny;j++){
        if(find(sp.piv,sp.piv+sp.rank,j)<sp.piv+sp.rank)continue;
        Vec z{};
        z[j]=1;
        for(int i=0;i<sp.rank;i++)z[sp.piv[i]]=r3(-sp.a[i][j]);
        choices[k++]=image(0,z,true);
    }
    chk(k==sp.ny-sp.rank);
    return k;
}
void expand(int k,Wrd a){
    while(k){
        --k;
        expand(k,a);
        a=a.shift(choices[k]);
        expand(k,a);
        a=a.shift(choices[k]);
    }
    check(a);
}
void solve9(int key){
    ++systems;
    Eq b[P]{};
    model.matrix(key,b);
    Space g;g.eliminate(b,model.ny);
    Vec z{};
    if(g.particular(b,z.data()))return;
    auto base=image(key,z);
    int n=nullspace(g);
    sample(base);if(n)sample(base.shift(choices[n-1]));
    ++feasible;++dims[n];
    expand(n,base);
}
int minuscode(int x,int y,int n){
    int v=0;
    for(int i=0;i<n;i++){
        v+=power3[i]*r3(x%3-y%3);
        x/=3;y/=3;
    }
    return v;
}
void solve18(int lo,int hi){
    Eq a[P]{};model.matrix(0,a);
    Space g;g.eliminate(a,model.ny);
    int n=nullspace(g);
    chk(model.ny==18&&n<=3);
    auto partial=[&](int key){
        Eq b[P]{};model.matrix(key,b);
        for(int i=0;i<P;i++)for(int j=0;j<18;j++)chk(a[i].co[j]==b[i].co[j]);
        Vec y{};
        int code=g.particular(b,y.data());
        return make_pair(code,image(key,y));
    };
    auto [v,r]=partial(0);
    vector<vector<Wrd>> table(power3[n]);
    for(int k=0;k<19683;k++){
        auto [t,w]=partial(k*19683);
        table[minuscode(v,t,n)].push_back(w.shift(r.opp()));
    }
    for(here=lo;here<hi;here++)if(least(here)){
        systems+=19683;
        auto [t,w]=partial(here);
        auto &list=table[t];
        feasible+=list.size();dims[n]+=list.size();
        if(!list.empty())sample(w.shift(list[0]));
        for(auto &x:list)expand(n,w.shift(x));
    }
}
int main(int argc,char**argv){
    chk(argc==4);
    string s=argv[1];int lo=atoi(argv[2]),hi=atoi(argv[3]);
    chk(s.size()==8&&lo>=0&&lo<hi&&hi<=19683);
    model.construct(s);
    direct=s.find('d')!=string::npos;
    setup();
    if(model.nt==18)solve18(lo,hi);
    else{
        chk(model.nt==9);
        for(here=lo;here<hi;here++)if(least(here))solve9(here);
    }
    U total=0,num=0;
    for(int i=0;i<=18;i++){total+=power3[i]*dims[i];num+=dims[i];}
    chk(total==steps[0]&&num==feasible);
    cout<<"shard "<<s<<" "<<lo<<" "<<hi<<" "<<systems<<" "<<feasible;
    for(int i=0;i<=18;i++)cout<<" "<<dims[i];
    for(auto x:steps)cout<<" "<<x;
    cout<<endl;
}
