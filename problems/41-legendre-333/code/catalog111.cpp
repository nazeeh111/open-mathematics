// Resolve the remaining H3 length-111 character-margin equations.
// Arguments: target index 0..4, larger number of threes, optional --graph.
// The 256 target has a separate two-program calculation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Wide=__uint128_t;
using U=uint64_t;
using Triple=array<int,3>;
using Word=array<int,6>;
struct E { int p,q; }; // p + q*omega
struct Letter {E value[2];int x,y,k;};
static Letter letters[100];
static const int target[5][2]={{-2,0},{-1,-1},{-1,0},{-3,1},{0,0}};
struct Side {int kind,flip; Triple perm,c;};
static const int ordinary[]={0,1,2,5,6,8},graphs[]={0,1,2,3,4,5};
static const int* labels=ordinary;
// Per pair, first then second. Transform to the target by a row
// permutation, optionally negating and advancing one column.
static constexpr Side axis[]={
    {0,0,{0,1,2},{3,-1,-1}},
    {0,0,{2,1,0},{1,-1,-1}},
    {0,0,{0,1,2},{3,-1,-1}},
    {1,1,{0,1,2},{-1,1,1}},
    {1,0,{0,1,2},{-1,3,-1}},
    {1,0,{1,2,0},{-1,-1,1}},
    {2,0,{0,1,2},{1,-1,1}},
    {3,1,{0,1,2},{3,-1,-1}},
    {2,0,{0,1,2},{1,1,-1}},
    {0,0,{2,1,0},{-3,1,1}},
    {4,0,{0,1,2},{-1,-1,3}},
    {3,0,{2,1,0},{1,-1,-1}},
};
static constexpr Side twisted[]={
    {2,0,{0,2,1},{1,3,-3}},
    {0,0,{0,2,1},{-1,-3,3}},
    {2,0,{0,2,1},{1,3,-3}},
    {3,1,{1,2,0},{3,-3,1}},
    {2,0,{0,1,2},{1,-3,3}},
    {1,1,{0,1,2},{1,-3,3}},
    {2,0,{0,1,2},{1,-3,3}},
    {3,0,{2,0,1},{3,-1,-3}},
    {1,0,{0,1,2},{1,3,-3}},
    {1,1,{0,1,2},{1,-3,3}},
    {1,0,{0,1,2},{1,3,-3}},
    {3,0,{2,0,1},{3,-1,-3}}
};
static const Side* directions=axis;
static E center[12];
static Triple columns[100][2];
static int orbit[37];
static Wide edge[6][6][100][100],base[6][100],atZero[12][6][100];
static constexpr Wide bits=(Wide(1)<<108)-1;
static Wide bias;
static void demand(bool b){if(!b){cerr<<"invalid 111 census\n";exit(2);}}
static inline int dot(E a,E b){
    // The constant coefficient in conjugate(a)*b, written in 1,omega.
    return (a.p-a.q)*b.p+a.q*b.q;
}
static E value(const Triple& v){return {(v[0]-v[2])/2,(v[1]-v[2])/2};}
static void setup(){
    vector<Triple> x;
    for(int i=0;i<12;i++)center[i]=value(directions[i].c);
    for(int a:{3,1,-1,-3})for(int b:{3,1,-1,-3})for(int c:{3,1,-1,-3})
        if(a+b+c==3)x.push_back({a,b,c});
    demand(x.size()==10);
    int index=0;
    for(auto a:x)for(auto b:x){
        for(int& y:b)y=-y;
        int m=0;for(int i=0;i<3;++i)m+=(abs(a[i])==3)+(abs(b[i])==3);
        columns[index][0]=a;columns[index][1]=b;
        letters[index++]={{value(a),value(b)},(a[0]+b[0])/2,(a[1]+b[1])/2,m};
    }
    orbit[0]=-1;
    for(int i=0,j=1;i<36;++i,j=2*j%37)orbit[j]=i%12;
    for(int l=0,s=1;l<12;++l,s=2*s%37){
        Wide weight=Wide(1)<<(9*l);
        bias+=256*weight;
        for(int u=0;u<37;++u){
            int i=orbit[u],j=orbit[(u+s)%37];
            if(i<0||j<0){
                int w=max(i,j);
                for(int c=0;c<12;++c)for(int a=0;a<100;++a){
                    auto v=letters[a].value[w%2];
                    int z=i<0?dot(center[c],v):dot(v,center[c]);
                    atZero[c][w/2][a]+=weight*z;
                }
            }else if(i/2==j/2){
                for(int a=0;a<100;++a)
                    base[i/2][a]+=weight*dot(letters[a].value[i%2],letters[a].value[j%2]);
            }else{
                for(int a=0;a<100;++a)for(int b=0;b<100;++b){
                    int z=dot(letters[a].value[i%2],letters[b].value[j%2]);
                    if(i<j)edge[j/2][i/2][b][a]+=weight*z;
                    else edge[i/2][j/2][a][b]+=weight*z;
                }
            }
        }
    }
}
static inline Wide canonical(Wide v){
    demand((v&bits)==v);
    Wide u=v;
    for(int h=1;h<6;++h){
        v=((v<<18)&bits)|(v>>90);
        u=min(u,v);
    }
    return u;
}
static U bucket(Wide x){
    U v=U(x)^U(x>>64)*0x9e3779b97f4a7c15ULL;
    v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;
    v=(v^(v>>27))*0x94d049bb133111ebULL;
    return v^(v>>31);
}
static U visits,raw,probes[6],matches[6];
static U encode(const Word& x){
    U c=0;
    for(int i:x)c=100*c+i;
    return c;
}
static Word decode(U x){
    Word v;
    for(int i=5;i>=0;--i){v[i]=x%100;x/=100;}
    return v;
}
static array<int,111> expand(int side,Word x){
    auto d=directions[side];
    int sgn=(((side&1)^d.flip)?-1:1);
    array<int,111> v;
    for(int i=0;i<111;++i){
        int o=orbit[i%37],t=0;
        while(d.perm[t]!=i%3)++t;
        if(o<0)v[i]=sgn*d.c[t];
        else{
            o=(o+12-d.flip)%12;
            v[i]=sgn*columns[x[o/2]][o%2][t];
        }
    }
    return v;
}
static void verify(int h,Word hi,Word lo){
    int job=h/2;
    ++probes[job];
    auto a=expand(h,hi);
    for(int r=0;r<6;r++){
        auto b=expand(h^1,lo);
        int s=0;
        for(;s<111;++s){
            int score=0;
            for(int j=0;j<111;++j)score+=a[j]*a[(j+s)%111]+b[j]*b[(j+s)%111];
            if(score!=(s?-6:662))break;
        }
        if(s==111){
            ++matches[job];
            cout<<"match "<<labels[job]<<" "<<encode(h%2?lo:hi)<<" "<<encode(h%2?hi:lo)<<endl;
        }
        rotate(lo.begin(),lo.begin()+1,lo.end());
    }
}
struct Table {
    static constexpr U mask=(U(1)<<40)-1;
    vector<U> data;
    size_t mod;
    void init(U size){
        size_t v=8;
        while(7*v<10*size)v*=2;
        data.assign(v,0);mod=v-1;
    }
    void add(U key,const Word& x){
        size_t p=key&mod;
        while(data[p])p=(p+1)&mod;
        data[p]=(key&~mask)|(1+encode(x));
    }
    void probe(U key,const Word& x,int role){
        size_t p=key&mod;
        while(data[p]){
            if(!((data[p]^key)&~mask))verify(role,x,decode((data[p]&mask)-1));
            p=(p+1)&mod;
        }
    }
};
static Table tables[12];
static bool writing;
static int roles[4],len;
static void test(const Word& x){
    Wide h=0;
    for(int i=0;i<6;++i){
        int v=x[i];
        h+=base[i][v];
        for(int j=0;j<i;++j)h+=edge[i][j][v][x[j]];
    }
    for(int m=0;m<len;m++){
        int role=roles[m];
        Wide y=h;
        for(int i=0;i<6;i++)y+=atZero[role][i][x[i]];
        if(!(visits&(visits-1))){
            E f[37];f[0]=center[role];
            for(int j=1;j<37;++j)f[j]=letters[x[orbit[j]/2]].value[orbit[j]%2];
            Wide exact=0;
            for(int r=0,s=1;r<12;++r,s=2*s%37){
                int t=0;
                for(int j=0;j<37;++j)t+=dot(f[j],f[(j+s)%37]);
                demand(abs(t)<256);
                exact+=Wide(t+256)<<(9*r);
            }
            demand(exact==bias+y);
        }
        Wide v=role%2?bias-y:bias+y;
        if(directions[role].flip)v=((v<<9)&bits)|(v>>99);
        U key=bucket(canonical(v));
        if(writing)tables[role].add(key,x);
        else tables[role^1].probe(key,x,role);
    }
}
static Word word;
static U possible[7][37][37][19];
static vector<int> last[7][7][7];
static void init_dp(){
    possible[0][18][18][0]=true;
    for(int j=0;j<100;++j){
        auto c=letters[j];
        last[c.x+3][c.y+3][c.k].push_back(j);
    }
    for(int n=1;n<=6;++n){
        for(int i=-3*(n-1);i<=3*(n-1);++i)for(int j=-3*(n-1);j<=3*(n-1);++j)
            for(int m=0;m<=18;++m)if(possible[n-1][i+18][j+18][m])
                for(auto& c:letters)if(m+c.k<=18)possible[n][i+18+c.x][j+18+c.y][m+c.k]+=possible[n-1][i+18][j+18][m];
    }
}
static void multisets(int i,int lo,int a,int b,int m){
    if(i==5){
        if(abs(a)>3||abs(b)>3||m>6)return;
        for(int k:last[a+3][b+3][m])if(k>=lo){
            word[5]=k;
            Word x=word;
            int copies=1;
            while(copies<6&&x[copies]==x[0])++copies;
            // Of all distinct permutations, enumerate the ones starting
            // at a minimum. If there is a tie, compare full rotations.
            U num=0;
            do{
                ++num;
                bool least=true;
                if(copies>1)for(int t=1;t<6;++t)if(x[t]==x[0]){
                    int j=1;while(j<6&&x[j]==x[(j+t)%6])++j;
                    if(j<6 && x[(j+t)%6]<x[j]){least=false;break;}
                }
                if(least){++visits;test(x);}
            }while(next_permutation(x.begin()+1,x.end()));
            raw+=num*6/copies;
        }
        return;
    }
    for(int k=lo;k<100;++k){
        auto c=letters[k];
        if(c.k>m)continue;
        int u=a-c.x,v=b-c.y;
        if(abs(u)>3*(5-i)||abs(v)>3*(5-i)||!possible[5-i][u+18][v+18][m-c.k])continue;
        word[i]=k;
        multisets(i+1,k,u,v,m-c.k);
    }
}
static U countRows(int typ,int k,int len=6){
    return possible[len][18+target[typ][0]][18+target[typ][1]][k];
}
static U orbitCount(int g,int k){
    U sum=0;
    // A word fixed by a shift repeats the same block 6/gcd(shift,6) times.
    for(int m:{1,6,3,2,3,6}){
        if(target[g][0]%m||target[g][1]%m||k%m)continue;
        sum+=possible[6/m][18+target[g][0]/m][18+target[g][1]/m][k/m];
    }
    demand(sum%6==0);
    return sum/6;
}
static void run(int typ,int k){
    visits=raw=0;
    multisets(0,0,target[typ][0],target[typ][1],k);
    demand(raw==countRows(typ,k)&&visits==orbitCount(typ,k));
    cout<<(writing?"list":"scan")<<" "<<typ<<" "<<k<<" "<<raw<<" "<<visits<<" roles";
    for(int i=0;i<len;i++)cout<<" "<<roles[i];
    cout<<endl;
}
int main(int argc,char** argv){
    bool twist=argc==4&&string(argv[3])=="--graph";
    if(argc!=3&&!twist)return 1;
    int budget=twist?17:18;
    if(twist){labels=graphs;directions=twisted;}
    int typ=atoi(argv[1]),m=atoi(argv[2]);
    demand(typ>=0&&typ<5&&m>=9&&m<=budget);
    setup();init_dp();
    vector<int> high;
    for(int r=0;r<12;r++){
        if(directions[r].kind!=typ||(2*m==budget&&(r%2)))continue;
        U n=orbitCount(directions[r^1].kind,budget-m);
        cout<<"side "<<r<<" counts "<<orbitCount(typ,m)<<" "<<n<<endl;
        if(!n)continue;
        high.push_back(r);
        tables[r^1].init(n);
    }
    if(high.empty())return 0;
    demand(high.size()<=4);
    writing=true;
    for(int g=0;g<5;g++){
        len=0;
        for(int r:high)if(directions[r^1].kind==g)roles[len++]=r^1;
        if(len)run(g,budget-m);
    }
    writing=false;
    len=0;
    for(int r:high)roles[len++]=r;
    run(typ,m);
    for(int j=0;j<6;++j)if(probes[j])cout<<"tests "<<labels[j]<<" "<<probes[j]<<" "<<matches[j]<<endl;
}
