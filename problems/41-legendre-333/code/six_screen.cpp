// First side of the common-10 test. Argument 2 disables reflection when nonzero.
// Input is the cosine table followed by trial index, X and A per job.
#include <algorithm>
#include <cmath>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Mask=array<U,6>;
using Triple=array<int,3>;
constexpr int step=2000000;
constexpr int coarse=28000000;
constexpr int fine=25846362;
static int cs[333];
static void require(bool v){if(!v){cerr<<"sign lift failure\n";exit(2);}}
static int first=0,last=1000000000;
static bool direct=false,reflect=true;
static int crt(int r,int j){return (37*r+297*j)%333;}
static I mag(int a,int b){return 4*(I(a)*a+I(a)*b+I(b)*b);}
static int nearest(int x){return (x+(x<0?-step/2:step/2))/step;}
static int sign(const Mask& a,int i){return 1-2*int((a[i/64]>>(i%64))&1);}
struct Block {
    Mask neg;
    // Real parts after multiplication by 1, omega, omega^2.
    Triple f[12];
};
struct Option {Triple val;Mask neg;};
struct Pieces {
    vector<Block> sets[3];
    int nine[9],small[111],t;
    vector<Option> letters[13];
    int weight[39][36];int whole[36];
    void prepare_total(){
        fill(whole,whole+36,0);
        for(int h=0;h<13;h++)for(int k=0;k<3;k++)for(int f=0,j=1;f<12;f++,j=j*2%37)
            for(int v=0;v<3;v++){
                int a=0;
                for(int u:{1,10,26}){
                    int c=crt(t+3*k,h?((1<<(h-1))%37)*u%37:0);
                    a+=cs[((37+9*j)*c+111*v)%333];
                    if(!h)break;
                }
                weight[3*h+k][3*f+v]=2*a;whole[3*f+v]+=a;
            }
    }
    void emit(const Mask& neg){
        Block a{};a.neg=neg;
        int sums[36];copy(whole,whole+36,sums);
        for(int h=0;h<13;h++)for(int k=0;k<3;k++){
            int j=crt(t+3*k,h?(1<<(h-1))%37:0);
            if(sign(neg,j)<0)for(int i=0;i<36;i++)sums[i]-=weight[3*h+k][i];
        }
        for(int i=0;i<36;i++)a.f[i/3][i%3]=sums[i];
        sets[t].push_back(a);
    }
    void list(int h,Triple sums,Mask x){
        if(h==13){
            require(sums==Triple{});
            emit(x);return;
        }
        for(auto& v:letters[h]){
            Triple u=sums;
            for(int k=0;k<3;k++)u[k]-=v.val[k];
            if(max({abs(u[0]),abs(u[1]),abs(u[2])})>12-h)continue;
            Mask y=x;
            for(int i=0;i<6;i++)y[i]|=v.neg[i];
            list(h+1,u,y);
        }
    }
    void init(){
        for(int& i:nine)require(bool(cin>>i));
        for(int& i:small)require(bool(cin>>i));
        for(t=0;t<3;t++){
            Triple a{};
            for(int k=0;k<3;k++){
                int v=nine[t+3*k],c=(v-1)%6?-1:1;
                require((v-c)%6==0);
                a[k]=(v-c)/3;
            }
            for(int h=0;h<13;h++){
                letters[h].clear();
                int j=h?((1<<(h-1))%37):0;
                int value=small[crt(t,j)%111];
                for(int u:{-1,1})for(int v:{-1,1})for(int w:{-1,1}){
                    if(u+v+w!=value)continue;
                    Triple signs={u,v,w};
                    Mask neg{};
                    bool ok=true;
                    for(int k=0;k<3;k++){
                        int r=t+3*k;
                        if(!h && (nine[r]-signs[k])%6)ok=false;
                        for(int l:{1,10,26}){
                            int i=crt(r,(j*l)%37);
                            require(small[i%111]==value);
                            if(signs[k]<0)neg[i/64]|=U(1)<<(i%64);
                        }
                    }
                    if(ok)letters[h].push_back({h?signs:Triple{},neg});
                }
            }
            prepare_total();
            list(0,a,Mask{});
            require(!sets[t].empty());
        }
    }
};
static Pieces rows[2];
static Mask merge(int which,const Triple& ids){
    Mask z{};
    for(int t=0;t<3;t++){
        const Mask& a=rows[which].sets[t][ids[t]].neg;
        for(int i=0;i<6;i++)z[i]|=a[i];
    }
    return z;
}
static void audit(int which,const Mask& a){
    int n[9]={},m[111]={};
    for(int i=0;i<333;i++){
        int v=sign(a,i);
        require(v==sign(a,crt(i,i*10)));
        n[i%9]+=v;m[i%111]+=v;
    }
    for(int i=0;i<9;i++)require(n[i]==rows[which].nine[i]);
    for(int i=0;i<111;i++)require(m[i]==rows[which].small[i]);
}
struct Grid {
    // For a rounded sum of the first two blocks return a bit set of
    // possible third blocks. Each input contributes a vertical interval.
    int r,w,n;
    vector<U> mask;
    const U* get(int p,int q)const{
        if(abs(p)>r || abs(q)>r)return nullptr;
        return &mask[((p+r)*w+q+r)*n];
    }
    void init(const vector<Block>& tail,int f){
        int hi=0;
        for(auto& a:tail)hi=max({hi,abs(a.f[f][0]),abs(a.f[f][1])});
        r=(hi+coarse+step-1)/step;
        w=2*r+1;n=(int(tail.size())+63)/64;
        mask.assign(size_t(w)*w*n,0);
        vector<U> toggle((w+1)*n);
        constexpr I lim=3*I(coarse)*coarse;
        for(int p=-r;p<=r;p++){
            fill(toggle.begin(),toggle.end(),0);
            for(int h=0;h<int(tail.size());h++){
                int a=step*p+tail[h].f[f][0],b=tail[h].f[f][1];
                if(abs(a)>coarse)continue;
                I m=lim-3*I(a)*a;
                I s=I(sqrt(double(m)));
                while(s*s>m)--s;
                while((s+1)*(s+1)<=m)++s;
                I off=I(2)*step*(r+3);
                I x=off-a-2*b;
                int lo=int((x-s+2*step-1)/(2*step))-(r+3)-1;
                int up=int((x+s)/(2*step))-(r+3)+1;
                if(lo+1>=up)continue;
                require(lo+1>=-r && up<=r+1&&x>=s);
                toggle[(lo+1+r)*n+h/64]^=U(1)<<(h%64);
                toggle[(up+r)*n+h/64]^=U(1)<<(h%64);
            }
            for(int q=0;q<w;q++)for(int h=0;h<n;h++){
                int j=q*n+h;
                if(q)toggle[j]^=toggle[j-n];
                mask[(p+r)*w*n+j]=toggle[j];
            }
        }
    }
};
static int mirror(const Block& x){
   for(int r=0;r<9;r++)for(int j=1;j<=18;j++){
       int d=sign(x.neg,crt(r,j))-sign(x.neg,crt(r,37-j));
       if(d)return d;
   }
   return 0;
}
struct Screen {
    Grid g[12];
    int side,perm[3];
    U visits=0,survivors=0;
    void keep(int i,int j,int k){
        ++survivors;
        Triple x{};
        x[perm[0]]=i;x[perm[1]]=j;x[perm[2]]=k;
        auto bits=merge(side,x);
        bool test=(survivors&(survivors-1))==0;
        if(test)audit(side,bits);
        cout<<x[0]<<" "<<x[1]<<" "<<x[2]<<"\n";
    }
    void run(int s){
        side=s;
        auto& z=rows[side].sets;
        for(int t=0;t<3;t++)perm[t]=t;
        sort(perm,perm+3,[&](int a,int b){return make_pair(z[a].size(),a)<make_pair(z[b].size(),b);});
        auto& a=z[perm[0]];auto& b=z[perm[1]];auto& c=z[perm[2]];
        int na=int(a.size()),nb=int(b.size()),nc=int(c.size());
        cout<<"blocks "<<s;for(auto& q:z)cout<<" "<<q.size();cout<<endl;
        if(!direct)for(int f=0;f<12;f++)g[f].init(c,f);
        int d=(perm[0]+3-perm[2])%3;
        require(d==1 || d==2);
        for(int i=first;i<min(na,last);++i)if(!reflect||mirror(a[i])<=0)for(int j=0;j<nb;++j){
            visits+=nc;
            const U* cut[36];
            int u[36],v[36],cost[36],order[36];
            bool empty=false;
            int high=0;
            for(int t=0;t<36;t++){
                int f=t/3,m=d*t%3,n=(3-m)%3;
                u[t]=a[i].f[f][m]+b[j].f[f][n];
                v[t]=a[i].f[f][(m+1)%3]+b[j].f[f][(n+1)%3];
                if(!direct){
                    int x=nearest(u[t]),y=nearest(v[t]);
                    cut[t]=g[f].get(x,y);
                    if(!cut[t]){empty=true;break;}
                    cost[t]=x*x+x*y+y*y;
                    if(cost[t]>cost[high])high=t;
                    order[t]=t;
                }
            }
            if(empty)continue;
            if(!direct){
                swap(order[0],order[high]);
                for(int t=1;t<4;t++){
                    int best=t;
                    for(int k=t+1;k<36;k++)if(cost[order[k]]>cost[order[best]])best=k;
                    swap(order[t],order[best]);
                }
            }
            for(int q=0;q<(nc+63)/64;q++){
                U mask=~U(0);
                if(!direct){
                    mask=cut[order[0]][q]&cut[order[1]][q]&cut[order[2]][q]&cut[order[3]][q];
                    for(int t=4;t<36&&mask;++t)mask&=cut[order[t]][q];
                }else if(nc-64*q<64)mask=(U(1)<<(nc-64*q))-1;
                while(mask){
                    int k=64*q+__builtin_ctzll(mask);mask&=mask-1;
                    require(k<nc);
                    bool ok=true;
                    for(int t=0;t<36;t++){
                        int f=t/3;
                        int x=u[t]+c[k].f[f][0],y=v[t]+c[k].f[f][1];
                        if(mag(x,y)>3*I(fine)*fine){ok=false;break;}
                    }
                    if(ok)keep(i,j,k);
                }
            }
        }
        cout<<"visit "<<side<<" "<<visits<<" retained "<<survivors<<endl;
    }
};

#include <ctime>
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int cut;require(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)require(bool(cin>>x)&&abs(x)<=1000000);
    int idx;direct=argc>1&&atoi(argv[1])==1;
    reflect=argc<3||atoi(argv[2])==0;
    while(cin>>idx){
       clock_t t=clock();
       rows[0]=Pieces{};
       rows[0].init();
       cout<<"trial "<<idx<<'\n';
       Screen a;a.run(0);
       cerr<<"trial "<<idx<<" t "<<(clock()-t)/double(CLOCKS_PER_SEC)<<" scanned "<<a.visits<<" kept "<<a.survivors<<endl;
    }
    require(cin.eof());
}
