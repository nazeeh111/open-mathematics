// Find compatible 111-compressions. Only the output witnesses are needed
// for existence; search counts or empty runs are not a decision algorithm.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Tri=array<int,3>;
using Row=array<int,111>;
struct Rec {U code,h;int next;};
vector<Rec> table;
vector<int> bucket;
Tri col[13][12];
int orb[37];
U mix[13][12][13][12],diag[13][12],goal;
int labels[13], mono[13][12], width[13];
unsigned ok[13][81][81][37];
long long leaves[2],tested,hits;
int pass,sg,limit;
string profile[2];
int step=2;
bool custom=false;
int letter(char s) {
    if(s=='+')return 3;
    if(s=='-')return -3;
    return 2*(s-'0')-9;
}
bool found;
Tri centers[2];
U seed=23773;
U random_weight() {
    seed+=0x9e3779b97f4a7c15ULL;U z=seed;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
Row expand(U code,int side) {
    Row x{};
    for(int j=0;j<111;++j) {
        int a=orb[j%37];
        x[j]=a==12?centers[side][j%3]:(side?-1:1)*col[a][(code>>(4*a))&15][j%3];
    }
    return x;
}
int margin(const Row& x) {
    // At each t and j, split the triple sum among 3 signs. Compute the
    // symmetric interval of attainable individual length-nine entries.
    int res=37;
    for(int t=0;t<3;++t) {
        int fixed=0,free=0;
        for(int j=t;j<111;j+=3) {
            if(abs(x[j])==3)fixed+=x[j]/3;
            else ++free;
        }
        res=min(res,free-abs(fixed));
    }
    return res;
}
static int best=-1;
void check(U a,U b){
    ++tested;
    Row x=expand(a,0),y=expand(b,1);
    for(int s=0;s<111;++s) {
        int p=0;
        for(int i=0;i<111;++i)p+=x[i]*x[(i+s)%111]+y[i]*y[(i+s)%111];
        if(p!=(s?-6:662))return;
    }
    ++hits;
    int score=min(margin(x),margin(y));
    if(score>best) {
        best=score;
        cout<<"margin "<<score<<"\n";
        for(const auto& q:{x,y}) {
            for(int t:q)cout<<t<<" ";
            cout<<"\n";
        }
        cout.flush();
    }
    if(score>=limit)found=true;
}
void init(Tri o,int sign) {
    sg=sign;
    seed=23773;
    goal=0;
    orb[0]=12;
    for(int i=0,z=1;i<36;++i,z=z*2%37)orb[z]=i%12;
    for(int i=0;i<12;++i){
        int k=0;
        for(int x=-3;x<=3;x+=2) for(int y=-3;y<=3;y+=2) {
            int total=custom?sign*letter(profile[pass][i]):3*(i%2?-1:1);
            int z=total-x-y;
            if(abs(z)<=3) {
                col[i][k]={x,y,z};
                mono[i][k++]=(abs(x)==3)+(abs(y)==3)+(abs(z)==3);
            }
        }
        width[i]=k;
    }
    width[12]=1;
    for(int t=0;t<3;++t) col[12][0][t]=o[t]*sign;
    for(auto& v:mix)for(auto& w:v)for(auto& t:w)fill(begin(t),end(t),U(0));
    for(int u=0;u<2;++u) for(int d=1;d<=32;d*=2){
        U weight=random_weight();
        goal-=6*weight;
        int s=d;while(s%3!=u)s+=37;
        for(int i=0;i<111;++i) {
            int j=(i+s)%111;
            int l=orb[i%37],r=orb[j%37],t=i%3,v=j%3;
            // The center is chosen first, the other orbits in order 0..11.
            if(l==12 || (r!=12 && l<r)){swap(l,r);swap(t,v);}
            for(int h=0;h<width[l];++h)for(int k=0;k<width[r];++k)
                mix[l][h][r][k]+=weight*col[l][h][t]*col[r][k][v];
        }
    }
    for(int i=0;i<12;++i)for(int j=0;j<width[i];++j)
        diag[i][j]=mix[i][j][12][0]+mix[i][j][i][j];
}
void make_dp(){
    memset(ok,0,sizeof(ok));
    ok[12][40][40][0]=1;
    for(int i=11;i>=0;--i) {
        int b=3*(11-i);
        for(int x=-b;x<=b;++x)for(int y=-b;y<=b;++y)for(int k=0;k<=b;++k)
            if(ok[i+1][40+x][40+y][k])for(int j=0;j<width[i];++j){
                Tri m=col[i][j];
                ok[i][40+x+m[0]][40+y+m[1]][k+mono[i][j]]|=1u<<j;
            }
    }
}
void visit(int i,int x,int y,int m,U code,U h){
    if(i==12) {
        ++leaves[pass];
        if(!pass) {
            for(int k=4*step;k<48;k+=4*step)
                if((((code<<k)|(code>>(48-k)))&((1ULL<<48)-1))<code)return;
            int& j=bucket[(h^(h>>29))&(bucket.size()-1)];
            table.push_back({code,h,j});j=int(table.size())-1;
        } else {
            h=goal-h;
            for(int j=bucket[(h^(h>>29))&(bucket.size()-1)];j>=0;j=table[j].next)
                if(table[j].h==h){check(table[j].code,code);if(found)return;}
        }
        return;
    }
    unsigned mask=ok[i][x+40][y+40][m];
    while(mask&&!found){
        int j=__builtin_ctz(mask);
        mask&=mask-1;
        U g=h+diag[i][j];
        for(int q=0;q<i;++q)g+=mix[i][j][q][labels[q]];
        labels[i]=j;
        Tri v=col[i][j];
        visit(i+1,x-v[0],y-v[1],m-mono[i][j],code|(U(j)<<(4*i)),g);
    }
}
int main(int argc,char** argv) {
    if(argc!=3&&argc!=5)return 1;
    if(argc==5){
        custom=true;step=12;
        for(int t=0;t<2;++t){
            profile[t]=argv[3+t];
            int sum=0;
            for(char c:profile[t]){
                if(c!='+'&&c!='-'&&(c<'0'||c>'9'))return 1;
                sum+=letter(c);
            }
            if(profile[t].size()!=12||sum!=0)return 1;
        }
        for(int s:{1,2,3,4,6}) {
            bool same=true;
            for(auto& v:profile)for(int i=0;i<12;++i)if(v[i]!=v[(i+s)%12])same=false;
            if(same){step=s;break;}
        }
    }
    int n=atoi(argv[1]);limit=atoi(argv[2]);
    Tri totals[2];
    for(auto& v:totals)for(int& s:v)if(!(cin>>s))return 2;
    int active=55;
    for(auto& v:centers)for(int& s:v){
        if(!(cin>>s))return 2;
        active-=abs(s)==3;
    }
    if(active%3||n<0||n>active/3)return 2;
    for(int t=0;t<2;++t){
        int sum=0,cen=0;
        for(int j=0;j<3;++j){
            int a=totals[t][j],b=centers[t][j];
            if((abs(b)!=1&&abs(b)!=3)||abs(a)>21||(a-b)%3)return 2;
            sum+=a;cen+=b;
        }
        if(sum!=1||cen!=1)return 2;
    }
    bucket.assign(1<<23,-1);table.reserve(5300000);
    for(pass=0;pass<2&&!found;++pass){
        init(centers[pass],pass?-1:1);
        if(pass==0||custom)make_dp();
        int x=sg*(totals[pass][0]-centers[pass][0])/3;
        int y=sg*(totals[pass][1]-centers[pass][1])/3;
        visit(0,x,y,pass?active/3-n:n,0,0);
    }
    cout<<"visits "<<leaves[0]<<" "<<table.size()<<" "<<leaves[1]<<" hits "<<hits<<" probes "<<tested<<"\n";
}
