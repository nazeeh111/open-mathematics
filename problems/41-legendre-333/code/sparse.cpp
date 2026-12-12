// Order-three-invariant projected pairs for the P=256 case with the
// quadratic-character 37 margins. The small list is kept in full. The
// other list uses the least rotation of six consecutive PAIRS of letters.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using Tri=array<int,3>;
using Word=array<int,12>;
static const Tri centers[2]={{1,1,-1},{-1,-1,3}};
static const Tri totals[2]={{-5,-5,11},{-13,5,9}};
static U weights[12],target,seed;
static int index37[37];
static void require(bool ok){if(!ok){cerr<<"failed P=256 check\n";exit(2);}}
static U random64(){
    U z=(seed+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
struct Entry {U hash,word;int next;};
static vector<Entry> items;
static vector<int> head;
static U hits,solutions;
struct Model {
    int side;
    Tri col[13][10];
    int cnt[12][10];
    U edge[12][10][13][10]{};
    U pre[12][10][6][100]{};
    U base[12][10]{};
    unsigned short mask[13][73][73][19]{};
    U num;
    Tri values(int j,U code)const{
        if(j==0)return centers[side];
        int i=index37[j];
        return col[i][(code>>(4*i))&15];
    }
    void init(int s){
        side=s;
        col[12][0]=centers[side];
        for(int j=0;j<12;++j){
            int k=0;
            for(int i=-3;i<=3;i+=2)for(int v=-3;v<=3;v+=2)for(int t=-3;t<=3;t+=2)
                if(i+v+t==((j+side)%2?-3:3)){
                    cnt[j][k]=(abs(i)==3)+(abs(t)==3)+(abs(v)==3);
                    col[j][k++]={i,v,t};
                }
            require(k==10);
        }
        // Contributions to the twelve correlations with first shift 1
        // and column shifts 2^j, computed directly in CRT coordinates.
        for(int j=0;j<12;++j)for(int i=0;i<37;++i){
            int a=index37[i],b=index37[(i+(1<<j))%37];
            for(int u=0;u<(a==12?1:10);++u)for(int v=0;v<(b==12?1:10);++v){
                int dot=0;
                for(int t=0;t<3;++t)dot+=col[a][u][t]*col[b][v][(t+1)%3];
                if(b==12||(a!=12&&a>=b))edge[a][u][b][v]+=weights[j]*dot;
                else edge[b][v][a][u]+=weights[j]*dot;
            }
        }
        for(int i=0;i<12;++i)for(int u=0;u<10;++u){
            base[i][u]=edge[i][u][i][u]+edge[i][u][12][0];
            for(int r=0;r<i/2;++r)for(int b=0;b<100;++b)
                pre[i][u][r][b]=edge[i][u][2*r][b/10]+edge[i][u][2*r+1][b%10];
        }
        mask[12][36][36][0]=1;
        for(int i=11;i>=0;--i){
            int b=3*(11-i);
            for(int x=36-b;x<=36+b;++x)for(int y=36-b;y<=36+b;++y)
                for(int m=0;m<=18;++m)if(mask[i+1][x][y][m])
                    for(int u=0;u<10;++u)if(m+cnt[i][u]<=18){
                        auto v=col[i][u];
                        mask[i][x+v[0]][y+v[1]][m+cnt[i][u]]|=1<<u;
                    }
        }
    }
    int labels[6];
    Word prefix{};
    template<bool reduced> void visit(int i,int x,int y,int m,int period,U h,U code);
};
static Model objects[2];

static void check(int side,U x,U y){
    ++hits;
    int a[2][111];
    for(int t=0;t<2;++t){
        int mass=0;
        for(int j=0;j<111;++j)mass+=a[t][j]=objects[t].values(j%37,t==side?x:y)[j%3];
        require(mass==1);
    }
    for(int s=0;s<111;++s){
        int q=0;
        for(int i=0;i<111;++i)for(auto& v:a)q+=v[i]*v[(i+s)%111];
        if(q!=(s?-6:662))return;
    }
    ++solutions;
    cout<<"witness\n";
    for(auto& v:a){for(int j:v)cout<<j<<" ";cout<<"\n";}
    cout.flush();
}
template<bool reduced> void Model::visit(int i,int x,int y,int m,int period,U h,U code){
    if(i==12){
        if(reduced&&12%period)return;
        ++num;
        if((num&(num-1))==0){
            U direct=0;
            for(int k=0;k<12;++k)for(int j=0;j<37;++j){
                Tri u=values(j,code),v=values((j+(1<<k))%37,code);
                for(int t=0;t<3;++t)direct+=weights[k]*u[t]*v[(t+1)%3];
            }
            require(direct==h);
            if(reduced)for(int rot=2;rot<12;rot+=2){
                Word rotated{};
                for(int j=0;j<12;++j)rotated[j]=prefix[(j+rot)%12];
                require(!(rotated<prefix));
            }
        }
        if(!reduced){
            int& f=head[(h^(h>>37))&(head.size()-1)];
            items.push_back({h,code,f});f=int(items.size()-1);
        }else{
            U want=target-h;
            for(int j=head[(want^(want>>37))&(head.size()-1)];j>=0;j=items[j].next)
                if(want==items[j].hash)check(side,code,items[j].word);
        }
        return;
    }
    unsigned set=mask[i][x][y][m];
    int ref=-1;
    if(reduced&&i>=period){
        if(i%2==0||prefix[i-1]==prefix[i-period-1]){
            ref=prefix[i-period];set&=(~0u)<<ref;
        }
    }
    while(set){
        int j=__builtin_ctz(set);set&=set-1;
        int p=period;
        prefix[i]=j;
        if(i%2){
            labels[i/2]=10*prefix[i-1]+j;
            if(reduced&&i>=period&&j!=ref)p=i+1;
        }
        U v=h+base[i][j];
        if(i%2)v+=edge[i][j][i-1][prefix[i-1]];
        for(int k=0;k<i/2;++k)v+=pre[i][j][k][labels[k]];
        auto c=col[i][j];
        visit<reduced>(i+1,x-c[0],y-c[1],m-cnt[i][j],p,v,code|(U(j)<<(4*i)));
    }
}
int main(int argc,char** argv){
    if(argc!=3)return 1;
    int small=atoi(argv[1]),m=atoi(argv[2]);
    require((small==0||small==1)&&m>=0&&m<=7);
    index37[0]=12;
    for(int i=0,j=1;i<36;i++,j=2*j%37)index37[j]=i%12;
    for(U& v:weights){v=random64();target-=6*v;}
    head.assign(1u<<(m<5?15:m==5?19:m==6?21:23),-1);
    for(int q=0;q<2;++q){
        int t=small^q;
        auto& obj=objects[t];
        obj.init(t);
        int x=36+(totals[t][0]-centers[t][0])/3,y=36+(totals[t][1]-centers[t][1])/3;
        if(!q)obj.visit<false>(0,x,y,m,2,0,0);
        else if(!items.empty())obj.visit<true>(0,x,y,18-m,2,0,0);
    }
    cout<<"split "<<small<<" "<<m<<" left "<<items.size()<<" right "<<objects[1-small].num
        <<" hits "<<hits<<" solutions "<<solutions<<"\n";
}
