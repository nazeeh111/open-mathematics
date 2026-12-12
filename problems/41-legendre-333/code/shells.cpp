// Exact, sparse-side calculation in Z/3 x F37 with character 37-profiles.
// Order the t totals, put the + character first and use an indicated center.
// Input: six sums followed by six central entries. Arguments: side and k,
// the side with fewer threes off the central column, and its count.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using W=array<int,12>;
using V=array<int,6>;
struct Letter {T a;int m,q,h,type;};
struct Allowed {int x,y;};
static void need(bool p){if(!p){cerr<<"consistency failure\n";exit(2);}}
static inline int trit(int a){int x=a%3;return x<0?x+3:x;}
static int orbit[37],rep[12],low;
static U wt[12],goal;
static int kind[4]={0,1,1,3};
static U solutions,probes;
static unsigned code3(const V& x){unsigned n=0;for(int i:x)n=3*n+trit(i);return n;}
static Letter makeLetter(T t){
    int a=(t[0]-t[2])/2,b=(t[1]-t[2])/2;
    int k=0;for(int x:t)k+=abs(x)==3;
    return {t,k,trit(b),trit((a+b)/3),k==3?3:trit(b)};
}
static inline int cycle(T a,T b,int s){
    return a[0]*b[s]+a[1]*b[(s+1)%3]+a[2]*b[(s+2)%3];
}
struct Key {U value;W word;int next;};
static vector<Key> store;
static vector<int> head;
static vector<V> possible[729];
static bool seen[729][729];
static U countLow,visited,classes,passed,actual;
struct Model {
    T sums,c;
    Letter letter[13][10];
    int dx,dy,k;
    U diagonal[12][10]{},edge[12][10][13][10]{};
    int side;
    W word{};
    int baseP,baseQ;
    void init(int a,int num){
        side=a;k=num;
        baseP=(c[0]-c[2])/2;baseQ=(c[1]-c[2])/2;
        dx=(sums[0]-c[0])/3;
        dy=(sums[1]-c[1])/3;
        need(c[0]+c[1]+c[2]==1&&sums[0]+sums[1]+sums[2]==1);
        need(dx*3==sums[0]-c[0]&&dy*3==sums[1]-c[1]);
        letter[12][0]=makeLetter(c);
        for(int j=0;j<12;j++){
            int n=0;
            for(int x:{-3,-1,1,3})for(int y:{-3,-1,1,3}){
                int z=((j+a)&1?-3:3)-x-y;
                if(abs(z)>3)continue;
                Letter t=makeLetter({x,y,z});
                need(kind[t.type]==t.m);
                letter[j][n++]=t;
            }
            need(n==10);
        }
        for(int r=0;r<12;r++)for(int v=0;v<37;v++){
            int i=orbit[v],j=orbit[(v+rep[r])%37];
            for(int b=0;b<(i==12?1:10);b++)for(int d=0;d<(j==12?1:10);d++){
                U w=wt[r]*cycle(letter[i][b].a,letter[j][d].a,1);
                if(j==12||(i!=12&&i>=j))edge[i][b][j][d]+=w;
                else edge[j][d][i][b]+=w;
            }
        }
        for(int i=0;i<12;i++)for(int j=0;j<10;j++)
            diagonal[i][j]=edge[i][j][12][0]+edge[i][j][i][j];
    }
    T at(int i)const{return i==12?c:letter[i][word[i]].a;}
    U fingerprint()const{
        U z=0;
        for(int i=0;i<12;i++){
            z+=diagonal[i][word[i]];
            for(int j=0;j<i;j++)z+=edge[i][word[i]][j][word[j]];
        }
        return z;
    }
    // Plain Eisenstein correlations recorded modulo 3 and 9.
    void digits(V& p,V& q)const{
        for(int r=0;r<6;r++){
            int real=0,om=0;
            for(int i=0;i<37;++i){
                T v=at(orbit[i]),u=at(orbit[(i+rep[r])%37]);
                int a=(v[0]-v[2])/2,b=(v[1]-v[2])/2;
                int x=(u[0]-u[2])/2,y=(u[1]-u[2])/2;
                real+=(a-b)*x+b*y;
                om+=a*y-b*x;
            }
            need((2*real-om)%3==0);
            p[r]=trit(om);q[r]=trit((2*real-om)/3);
        }
    }
    void record(){
        countLow++;
        V p,q;
        digits(p,q);
        for(int i=0;i<6;i++){p[i]=trit(-p[i]);q[i]=trit(-q[i]);}
        unsigned a=code3(p),b=code3(q);
        if(!seen[a][b]){
            seen[a][b]=true;
            possible[a].push_back(q);
        }
        U key=goal-fingerprint();
        auto& j=head[key&(head.size()-1)];
        store.push_back({key,word,j});j=int(store.size())-1;
    }
    void enumerate(int i,int a,int b,int t){
        if(t<0||max({abs(a),abs(b),abs(t)})>3*(12-i))return;
        if(i==12){
            if(a==0&&b==0&&t==0)record();
            return;
        }
        for(int x=0;x<10;++x){
            const auto& v=letter[i][x];
            if(v.m>t)continue;
            word[i]=x;
            enumerate(i+1,a-v.a[0],b-v.a[1],t-v.m);
        }
    }
};
static Model model[2];
static void verify(const W& x){
    ++probes;
    model[low].word=x;
    for(int r=0;r<3;++r)for(int j=0;j<37;++j){
        int z=0;
        for(auto& m:model)for(int i=0;i<37;++i)z+=cycle(m.at(orbit[i]),m.at(orbit[(i+j)%37]),r);
        if(z!=(r||j?-6:662))return;
    }
    ++solutions;
    cout<<"match";
    for(auto& m:model){cout<<" ";for(int x:m.word)cout<<x;}
    cout<<endl;
}
struct Solver{
    W type{};
    vector<Allowed> pair[6][4][4][3];
    const vector<Allowed>* options[6];
    Model& f;
    V expectedA,expectedB;
    explicit Solver(Model& g):f(g){
        for(int i=0;i<6;++i)for(int x=0;x<10;x++)for(int y=0;y<10;y++){
            auto a=f.letter[i][x],b=f.letter[i+6][y];
            pair[i][a.type][b.type][trit(a.h+b.h)].push_back({x,y});
        }
    }
    void choose(int i,int x,int y){
        if(i==6){
            if(x||y)return;
            ++actual;
            if(!(actual&(actual-1))){
                V a,b;
                f.digits(a,b);
                need(a==expectedA&&b==expectedB);
            }
            U key=f.fingerprint();
            for(int j=head[key&(head.size()-1)];j>=0;j=store[j].next)
                if(key==store[j].value)verify(store[j].word);
            return;
        }
        int d=6*(5-i);
        for(auto v:*options[i]){
            T a=f.letter[i][v.x].a,b=f.letter[i+6][v.y].a;
            int p=x-a[0]-b[0],q=y-a[1]-b[1];
            // After index i, each remaining opposite pair (r,r+6)
            // has grand sum 6*(-1)^(r+side). The third residual
            // is the grand sum of the suffix minus p and q.
            int R=(i%2?0:(f.side?6:-6));
            if(max({abs(p),abs(q),abs(R-p-q)})>d)continue;
            f.word[i]=v.x;
            f.word[i+6]=v.y;
            choose(i+1,p,q);
        }
    }
    void use(){
        ++classes;
        int u[13]={},total=0;
        for(int i=0;i<12;i++){u[i]=type[i]%3;total+=u[i];}
        if(trit(2*total-f.dx-2*f.dy))return;
        V d{};
        for(int i=0;i<6;i++)expectedA[i]=trit((f.baseP+f.baseQ)*(u[i]-u[i+6]));
        const auto& list=possible[code3(expectedA)];
        if(list.empty())return;
        for(int i=0;i<6;i++){
            int n=(f.baseQ-f.baseP)*(u[i]+u[i+6]);
            for(int j=0;j<37;j++)n+=2*u[orbit[j]]*u[orbit[(j+rep[i])%37]];
            d[i]=trit(n);
        }
        for(const auto& s:list){
            bool ok=true;
            int l=0;
            for(int i=0;i<6;i++){
                int h=trit(s[i]-d[i]);
                const auto& v=pair[i][type[i]][type[i+6]][h];
                if(v.empty()){ok=false;break;}
                l+=h;
                options[i]=&v;
            }
            if(!ok||trit(2*l-f.dx-f.dy))continue;
            ++passed;expectedB=s;
            choose(0,f.dx,f.dy);
        }
    }
    void shapes(int i,int k){
        if(k<0||k>3*(12-i))return;
        if(i==12){
            ++visited;
            for(int r=2;r<12;r+=2){
                int j=0;
                while(j<12&&type[j]==type[(j+r)%12])++j;
                if(j<12&&type[j]>type[(j+r)%12])return;
            }
            use();
            return;
        }
        for(int t=0;t<4;++t){
            type[i]=t;
            shapes(i+1,k-kind[t]);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    low=atoi(argv[1]);
    int k=atoi(argv[2]);
    need(k>=0&&k<=7&&(low==0||low==1));
    orbit[0]=12;
    for(int i=0,t=1;i<36;i++,t=t*2%37){
        orbit[t]=i%12;
        if(i<12)rep[i]=t;
    }
    U seed=732894;
    for(auto& v:wt){
        seed+=0x9e3779b97f4a7c15ULL;
        U y=(seed^(seed>>30))*0xbf58476d1ce4e5b9ULL;
        y=(y^(y>>27))*0x94d049bb133111ebULL;
        v=y^(y>>31);goal-=6*v;
    }
    int threes=0;
    for(auto& f:model)for(int& u:f.sums)need(bool(cin>>u));
    for(auto& f:model)for(int& u:f.c){need(bool(cin>>u));threes+=abs(u)==3;}
    need(threes==1||threes==4);
    int budget=threes==1?18:17;
    head.assign(1u<<(k<4?13:k==4?16:k==5?19:k==6?22:24),-1);
    for(int i=0;i<2;++i)model[i].init(i,i==low?k:budget-k);
    Model& f=model[low];
    f.enumerate(0,f.dx,f.dy,k);
    if(countLow){
        Solver v(model[low^1]);
        v.shapes(0,budget-k);
    }
    cout<<"split "<<low<<" "<<k<<" counts "<<countLow<<" "<<visited<<" "<<classes<<" "
        <<passed<<" "<<actual<<" "<<probes<<" "<<solutions<<endl;
}
