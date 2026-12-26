// Independent trace-circle verification. Start with all 333 trace pairs.
// Build norm fibers directly by distance from a chosen center. The grid
// is used only for rejection. Keep the exact test in the last step.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using T=array<int,3>;
using X=array<int,9>;
struct Point {int x=0,y=0;};
constexpr int N=54,R=25846400,step=1900000;
static int c[333],u[333],v[333],id[333],angles[333][N];
static void need(bool ok){if(!ok){cerr<<"invalid data or computation\n";exit(2);}}
struct Part{
    U bits=0;
    bool line=false;
    Point f[N];
};
static map<T,vector<Part>> by[3];
static void fill_layer(int t,const set<T>& targets){
    vector<int> rr;
    for(int j=t;j<333;j+=3)if(j%111&&j<=121*j%333&&j<=322*j%333){
        id[j]=id[121*j%333]=id[322*j%333]=int(rr.size());
        rr.push_back(j);
    }
    need(int(rr.size())==36+(t!=0));
    set<U> masks,lines;
    for(int d=0;d<133;d++){
        U cells[11]{};
        for(int j:rr){
            int a=u[j],b=v[j],z;
            if(d==0)z=a;
            else if(d<=11)z=(d-1)*a+b;
            else{
                a-=(d-12)%11;b-=(d-12)/11;
                z=a*a+b*b;
            }
            cells[z%11]|=U(1)<<id[j];
        }
        for(int k=0;k<2048;k++){
            U m=0;
            for(int r=0;r<11;r++)if(k>>r&1)m|=cells[r];
            masks.insert(m);
            if(d<12)lines.insert(m);
        }
    }
    for(U m:masks){
        bool least=true;
        if(t==1)for(int d:{112,223}){
            U rot=0;
            for(int j:rr)if(m>>id[j]&1)rot|=U(1)<<id[j*d%333];
            need(masks.count(rot)==1&&lines.count(rot)==lines.count(m));
            if(rot<m)least=false;
        }
        if(!least)continue;
        T sums{};
        auto sign=[&](int j){return (j%111?(m>>id[j]&1):j==0)?-1:1;};
        for(int j=t;j<333;j+=3)sums[j%9/3]+=sign(j);
        if(!targets.count(sums))continue;
        Part p{};p.bits=m;p.line=lines.count(m)!=0;
        for(int j=t;j<333;j+=3)if(sign(j)<0)for(int k=0;k<N;k++){
            int i=angles[j][k];
            p.f[k].x-=2*c[i];p.f[k].y-=2*c[(i+111)%333];
        }
        if(t==2)for(int i=18;i<N;i++)
            need(p.f[i].x==p.f[i%18].x&&p.f[i].y==p.f[i%18].y);
        by[t][sums].push_back(p);
    }
}
static I sq(I a,I b){return (2*a+b)*(2*a+b)+3*b*b;}
static int roundstep(int x){return (x+(x>=0?step/2:-step/2))/step;}
struct Grid {
    int width=0,xmin=0,xmax=0,ymin=0,ymax=0;
    vector<U> bits;
    vector<int> weight;
    void build(const vector<Part>& last,int f){
        width=(int(last.size())+63)/64;
        for(auto& p:last){
            int x=-p.f[f].x,y=-p.f[f].y;
            xmin=min(xmin,roundstep(x-R-step));xmax=max(xmax,roundstep(x+R+step));
            ymin=min(ymin,roundstep(y-R-step));ymax=max(ymax,roundstep(y+R+step));
        }
        int cells=(xmax-xmin+1)*(ymax-ymin+1);
        bits.assign(cells*width,0);weight.assign(cells,0);
        for(int i=0;i<int(last.size());i++){
            auto [a,b]=last[i].f[f];
            int k=roundstep(-a),l=roundstep(-b);
            int radius=2+R/step;
            for(int x=max(xmin,k-radius);x<=min(xmax,k+radius);x++){
                int h=x*step+a;if(abs(h)>R+step)continue;
                for(int y=max(ymin,l-radius);y<=min(ymax,l+radius);y++){
                    if(sq(h,y*step+b)>3*I(R+step)*(R+step))continue;
                    int z=(x-xmin)*(ymax-ymin+1)+y-ymin;
                    bits[z*width+i/64]|=U(1)<<(i%64);weight[z]++;
                }
            }
        }
    }
    const U* lookup(Point u,int& n)const{
        int x=roundstep(u.x),y=roundstep(u.y);
        if(x<xmin||x>xmax||y<ymin||y>ymax)return nullptr;
        int z=(x-xmin)*(ymax-ymin+1)+y-ymin;
        n=weight[z];return n?&bits[z*width]:nullptr;
    }
};
struct Search {
    Grid g[18];vector<U> fresh;
    U count=0,hits=0;
    void pair(const Part& a,const Part& b,const vector<Part>& last){
        const U* use[N];
        Point sum[N];int cost[N],order[N];
        bool skip=a.line&&b.line;
        int n=int(last.size());
        for(int i=0;i<N;i++){
            sum[i]={a.f[i].x+b.f[i].x,a.f[i].y+b.f[i].y};
            use[i]=g[i%18].lookup(sum[i],cost[i]);if(!use[i])return;
            order[i]=i;
        }
        for(int h=0;h<5;h++){
            int k=h;
            for(int i=h+1;i<N;i++)if(cost[order[i]]<cost[order[k]])k=i;
            swap(order[h],order[k]);
        }
        for(int k=0;k<g[0].width;k++){
            U z=use[order[0]][k]&use[order[1]][k]&use[order[2]][k]&use[order[3]][k]&use[order[4]][k];
            if(skip)z&=fresh[k];
            for(int h=5;h<N&&z;h++)z&=use[order[h]][k];
            for(;z;z&=z-1){
                int j=k*64+__builtin_ctzll(z);need(j<n);
                const auto& p=last[j];
                need(!skip||!p.line);
                int i=0;
                for(;i<N;i++)if(sq(sum[i].x+p.f[i].x,sum[i].y+p.f[i].y)>3*I(R)*R)break;
                if(i==N){
                    hits++;
                    cout<<"row "<<a.bits<<" "<<b.bits<<" "<<p.bits<<"\n";
                }
            }
        }
    }
    void run(const array<T,3>& x){
        const auto& last=by[2].at(x[2]);
        fresh.resize((last.size()+63)/64);
        int n=0;
        for(int j=0;j<int(last.size());j++)if(!last[j].line){fresh[j/64]|=U(1)<<(j%64);n++;}
        for(int f=0;f<18;f++)g[f].build(last,f);
        for(auto& a:by[0].at(x[0]))for(auto& b:by[1].at(x[1])){
            count+=a.line&&b.line?size_t(n):last.size();
            pair(a,b,last);
        }
        cout<<"done "<<count<<" "<<hits<<endl;
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int k;need(bool(cin>>k)&&k==25846028);
    for(int& z:c)need(bool(cin>>z)&&abs(z)<=1000000);
    for(int i=0;i<333;i++)need(bool(cin>>u[i]>>v[i])&&min(u[i],v[i])>=0&&max(u[i],v[i])<=10);
    set<int> seen;int j=0;
    for(int s=0;s<3;s++)for(int t:{0,1})for(int l=0;l<(t?12:6);l++){
        int d=(9*(1<<l)+37*t+111*s)%333;
        for(int i=0;i<333;i++)angles[i][j]=(d*i+111*s)%333;
        for(int h:{1,-1,121,-121,322,-322})need(seen.insert((d*h%333+333)%333).second);
        j++;
    }
    need(j==54&&seen.size()==324);
    vector<array<T,3>> rows;
    while(cin>>k){
        X x{};x[0]=k;
        for(int i=1;i<9;i++)need(bool(cin>>x[i]));
        if((x[0]+60)%6!=5 || x[1]<x[2])continue;
        array<T,3> r;
        for(int t=0;t<3;t++)r[t]={x[t],x[t+3],x[t+6]};
        rows.push_back(r);
    }
    sort(rows.rbegin(),rows.rend());
    need(cin.eof()&&rows.size()==28&&argc>=2);
    set<T> sets[3];
    for(int z=1;z<argc;z++)for(int t=0;t<3;t++)sets[t].insert(rows.at(atoi(argv[z]))[t]);
    for(int t=0;t<3;t++)fill_layer(t,sets[t]);
    for(int z=1;z<argc;z++){
        clock_t start=clock();
        Search job;job.run(rows.at(atoi(argv[z])));
        cerr<<argv[z]<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
}
