// Independent exact 111-projection search with three-class power 256,
// prescribed quadratic-character margins and common action j -> 10 j.
// Usage: paley256 m, 2 <= m <= 9. Folds together m and 18-m.
// Each list uses multisets of 6 two-column letters. No probabilistic filter.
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
static const E center[2]={{1,1},{0,-2}};
static int orbit[37];
static Wide edge[6][6][100][100],base[6][100],atZero[2][6][100];
static constexpr Wide bits=(Wide(1)<<108)-1;
static Wide bias;
static void demand(bool b){if(!b){cerr<<"invalid P=256 calculation\n";exit(2);}}
static inline int dot(E a,E b){
    // The constant coefficient in conjugate(a)*b, written in 1,omega.
    return (a.p-a.q)*b.p+a.q*b.q;
}
static E value(const Triple& v){return {(v[0]-v[2])/2,(v[1]-v[2])/2};}
static void setup(){
    vector<Triple> x;
    for(int a:{3,1,-1,-3})for(int b:{3,1,-1,-3})for(int c:{3,1,-1,-3})
        if(a+b+c==3)x.push_back({a,b,c});
    demand(x.size()==10);
    int index=0;
    for(auto a:x)for(auto b:x){
        for(int& y:b)y=-y;
        int m=0;for(int i=0;i<3;++i)m+=(abs(a[i])==3)+(abs(b[i])==3);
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
                for(int c=0;c<2;++c)for(int a=0;a<100;++a){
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
struct Table {
    vector<Wide> entries;
    size_t mask;
    void init(size_t n){
        mask=1;while(3*mask<4*n+4)mask*=2;
        entries.assign(mask,0);--mask;
    }
    bool lookup(Wide x,bool store){
        demand(x!=0);
        size_t j=bucket(x)&mask;
        while(entries[j]&&entries[j]!=x)j=(j+1)&mask;
        if(entries[j])return true;
        if(store)entries[j]=x;
        return false;
    }
};
static Table small[2];
static U visits,raw,matched;
static bool writing;
static void test(const Word& x){
    Wide h=0,y=0,z=0;
    for(int i=0;i<6;++i){
        int v=x[i];
        h+=base[i][v];
        y+=atZero[0][i][v];
        z+=atZero[1][i][v];
        for(int j=0;j<i;++j)h+=edge[i][j][v][x[j]];
    }
    if(!(visits&(visits-1))){
        // Spot-check against the 37-entry Eisenstein correlation.
        for(int c=0;c<2;++c){
            E f[37];f[0]=center[c];
            for(int j=1;j<37;++j)f[j]=letters[x[orbit[j]/2]].value[orbit[j]%2];
            Wide exact=0;
            for(int r=0,s=1;r<12;++r,s=2*s%37){
                int a=0;
                for(int j=0;j<37;++j)a+=dot(f[j],f[(j+s)%37]);
                demand(abs(a)<256);
                exact+=Wide(a+256)<<(9*r);
            }
            demand(exact==bias+h+(c?z:y));
        }
    }
    Wide a=canonical(bias+h+y),b=canonical(bias-h-z);
    if(writing){
        small[0].lookup(a,true);
        small[1].lookup(b,true);
    }else{
        bool u=small[1].lookup(a,false),v=small[0].lookup(b,false);
        if(u||v){
            cout<<"match "<<u<<" "<<v;for(int k:x)cout<<" "<<k;
            cout<<"\n";cout.flush();matched+=u+v;
        }
    }
}
static Word word;
static bool possible[7][37][37][19];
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
                for(auto& c:letters)if(m+c.k<=18)possible[n][i+18+c.x][j+18+c.y][m+c.k]=true;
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
                    if(j==6||x[(j+t)%6]<x[j]){least=false;break;}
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
int main(int argc,char** argv){
    if(argc!=2)return 1;
    const int m=atoi(argv[1]);
    demand(m>=2&&m<=9);
    const U sizes[]={0,0,132,1326,23760,177540,1245450,5916240,22179330,64409850,
        147359520,285414300,484130412,722990016,972351420,1210763640,1354312440};
    setup();init_dp();
    for(auto& t:small)t.init(sizes[m]/6);
    for(int pass=0;pass<2;++pass){
        if(pass&&m==9){
            for(Wide x:small[0].entries)if(x&&small[1].lookup(x,false))++matched;
            cout<<"intersection "<<matched<<endl;
            break;
        }
        writing=pass==0;
        visits=raw=0;
        int k=pass?18-m:m;
        multisets(0,0,-1,-1,k);
        demand(visits*6==raw&&raw==sizes[k]);
        cout<<"k "<<k<<" counts "<<raw<<" "<<visits<<" matched "<<matched<<endl;
    }
}
