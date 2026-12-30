// The remaining order-37 column sums for one pair of mixed templates.
// Generate one representative modulo the common rotation of every chosen triple.
// The reported final arrays include all individual column sums.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,37>;
constexpr int N=55, R=19;
constexpr U ONE=((U(1)<<(2*R))-1)/3;
int mod(int x){return (x%3+3)%3;}
int lg(W const&a,int d){
    int s=0;
    for(int i=0;i<37;i++)s+=a[i]*a[(i+d)%37];
    return s;
}
inline U add(U a,U b){
    U u=a&ONE,v=(a>>1)&ONE,s=b&ONE,t=(b>>1)&ONE;
    U e=ONE^u^v,f=ONE^s^t;
    return ((u&f)|(s&e)|(v&t)) | (((v&f)|(t&e)|(u&s))<<1);
}
struct Var {
    int j, w, n=0; // w=0 for a skew pair, w=1 for an individual entry of y
    int value[3],cost[3],tie[3]{},index[3]{-1,-1,-1};
    U image[3]{};
    int score=0;
};
struct Leaf{U mask,options;};
struct Scan{
    Var a[N];
    W x{},y{};
    int j0[N],back[N];
    int m[20][N+1]{};
    int budget,ordered[R];
    U init=0;
    vector<int> first,last,piv,loose;
    int ncycle=0,groups[18][3]{};
    U configs[4][4]{},badmask[3]{};
    int vals[N]{},extra[N]{},pivotcost[R][3]{};
    int num[19]{},suffix_width;
    U visit=0,good=0,check=0,found=0,ext=0,full=0,zero=0,filtered=0;
    int tag;
    int idx(int s,int j){return s?18+j:j0[j];}
    void construct(int v,int j,int u,int w,int b){
        Var &r=a[v];
        r.j=j;r.w=b;
        vector<int> q;
        for(int t=-3;t<=3;t+=2)if(abs(t+2*u)<=3&&abs(t+2*w)<=3)q.push_back(3*t+2*(u+w));
        sort(q.begin(),q.end(),[](int x,int y){return x*x!=y*y?x*x<y*y:x<y;});
        assert(!q.empty());
        for(int h:q){
            int c=(2-b)*(h*h-q[0]*q[0])/24;
            int d=mod((h-q[0])/6);
            if(r.index[d]!=-1){
                int k=r.index[d];
                assert(h==-r.value[k]&&abs(h)==9&&r.cost[k]==c);
                r.tie[k]=1;
            }else{
                int k=r.index[d]=r.n++;
                r.value[k]=h;r.cost[k]=c;
                r.score+=1<<(6-c);
            }
        }
        if(!b){
            x[j]=q[0];x[37-j]=-x[j];
            j0[j]=v;
        }else y[j]=q[0];
    }
    void build(){
        int p=1;
        int c[37][2];
        for(int r=0;r<6;r++){
            int u,w;cin>>u>>w;
            for(int t=0;t<3;t++){
                int j=p*(t==0?1:t==1?10:26)%37;
                construct(3*r+t,j,u,w,0);
            }
            p=2*p%37;
        }
        for(int j=0;j<37;j++){
            cin>>c[j][0]>>c[j][1];
            construct(18+j,j,c[j][0],c[j][1],1);
        }
        assert(cin);x[0]=1;
        budget=650-lg(x,0)-lg(y,0);
        assert(budget>=0&&budget%24==0);budget/=24;
        for(int d=0;d<19;d++){
            int k=668*(d==0)-18-lg(x,d)-lg(y,d);
            assert(k%12==0);
            m[d][N]=mod(k/12);
        }
        int k=1-accumulate(y.begin(),y.end(),0);
        assert(k%6==0);
        m[19][N]=mod(k/6);
        for(int i=0;i<N;i++){
            const Var&v=a[i];int j=v.j;
            auto&b=v.w?y:x;
            for(int d=0;d<19;d++){
                int s=b[(j+d)%37]+b[(j+37-d)%37];
                if(!v.w)s-=b[(37-j+d)%37]+b[(74-j-d)%37];
                m[d][i]=mod(s/2);
            }
            m[19][i]=v.w;
        }
        vector<int> order;
        for(int i=0;i<N;i++)if(a[i].n>1)order.push_back(i);
        stable_sort(order.begin(),order.end(),[&](int i,int j){return a[i].score>a[j].score;});
        for(int i:order){
            int r=piv.size(),l=r;
            while(l<20&&!m[l][i])l++;
            if(l==20){loose.push_back(i);continue;}
            swap(m[r],m[l]);
            int h=m[r][i];
            for(int &v:m[r])v=v*h%3;
            for(int j=0;j<20;j++)if(j!=r&&m[j][i]){
                int z=m[j][i];
                for(int u=0;u<=N;u++)m[j][u]=mod(m[j][u]-z*m[r][u]);
            }
            piv.push_back(i);
        }
        assert(piv.size()==R&&m[R][N]==0);
        for(int i:loose)assert(!m[R][i]);
        // Put the cheapest binary and ternary constraints together.
        iota(ordered,ordered+R,0);
        stable_sort(ordered,ordered+R,[&](int i,int j){
            const auto&u=a[piv[i]];const auto&v=a[piv[j]];
            if(u.n!=v.n)return u.n<v.n;
            return u.score<v.score;
        });
        for(int k=0;k<R;k++){
            int r=ordered[k],i=piv[r];
            for(int h=0;h<R;h++)assert(m[r][piv[h]]==(r==h));
            init|=U(m[r][N])<<(2*k);
            for(int l=0;l<3;l++){
                int idx=a[i].index[l];
                int w=idx<0?99:a[i].cost[idx];
                pivotcost[k][l]=w;
                if(w==99)badmask[l]|=U(1)<<(2*k);
                else for(int j=0;j<3;j++)if(w>>j&1)configs[l][j]|=U(1)<<(2*k);
            }
            for(int j:loose)for(int l=0;l<a[j].n;l++){
                int d=(a[j].value[l]-a[j].value[0])/6;
                a[j].image[l]|=U(mod(-d*m[r][j]))<<(2*k);
            }
        }
        vector<bool> free(N,false);
        for(int i:loose)free[i]=true;
        // The trits for whole free triples may first be put in least rotation.
        // All omitted signs of magnitude nine are still expanded at the end.
        vector<pair<int,array<int,3>>> whole;
        for(int j=0;j<18;j+=3)if(free[j]&&free[j+1]&&free[j+2])
            whole.push_back({-a[j].score,{j,j+1,j+2}});
        for(int j=1;j<37;j++){
            int b=j*10%37,c=j*26%37;
            if(b<j||c<j)continue;
            if(free[j+18]&&free[b+18]&&free[c+18])
                whole.push_back({-a[j+18].score,{j+18,b+18,c+18}});
        }
        sort(whole.begin(),whole.end());
        for(auto& g:whole){
            if(ncycle==3)break;
            auto z=g.second;
            for(int k=0;k<3;k++){
                int i=z[k];assert(free[i]);free[i]=false;
                int base=z[0];assert(a[i].n==a[base].n);
                for(int t=0;t<a[i].n;t++)assert(a[i].value[t]==a[base].value[t]);
                first.push_back(i);groups[ncycle][k]=i;
            }
            ncycle++;
        }
        int count=1;
        for(int i:loose)if(free[i]){
            if(count*a[i].n<=suffix_width&&last.size()<30){
                last.push_back(i);count*=a[i].n;
            }else first.push_back(i);
        }
        stable_sort(first.begin()+ncycle*3,first.end(),[&](int i,int j){return a[i].score<a[j].score;});
        assert(first.size()+last.size()==loose.size());
    }
    void test(int n){
        if(n){
            int j=extra[n-1];
            test(n-1);
            vals[j]=-vals[j];test(n-1);vals[j]=-vals[j];return;
        }
        ++check;
        W b{},c{};
        b[0]=1;
        for(int i=0;i<18;i++){b[a[i].j]=vals[i];b[37-a[i].j]=-vals[i];}
        for(int j=0;j<37;j++)c[j]=vals[18+j];
        if(accumulate(c.begin(),c.end(),0)!=1)return;
        ++ext;
        assert(lg(b,0)+lg(c,0)==650);
        for(int d=1;d<=18;d++)if(lg(b,d)+lg(c,d)!=-18)return;
        cout<<"pair "<<tag;
        for(int v:b)cout<<" "<<v;
        for(int v:c)cout<<" "<<v;
        cout<<endl;found++;
    }
    inline void match(U word,U options){
        U lo=(word&ONE),hi=((word>>1)&ONE),z=ONE^lo^hi;
        if((z&badmask[0])|(lo&badmask[1])|(hi&badmask[2]))return;
        int sum=0;
        for(int j=0;j<3;j++)sum+=__builtin_popcountll((z&configs[0][j])|(lo&configs[1][j])|(hi&configs[2][j]))<<j;
        if(sum!=need)return;
        ++good;
        int n=0;
        auto set=[&](int i,int k){vals[i]=a[i].value[k];if(a[i].tie[k])extra[n++]=i;};
        for(int i:first)set(i,choice[i]);
        for(int i:last){set(i,options&3);options>>=2;}
        for(int k=0;k<R;k++){
            int j=piv[ordered[k]],q=a[j].index[(word>>(2*k))&3];assert(q>=0);set(j,q);
        }
        test(n);
    }
    struct Block{U costmask[19][3][4]{};int start=0,amount=0;};
    vector<vector<Leaf>> suffix;
    vector<Block> bv;
    int choice[N]{};
    int lb[33]{},ub[33]{},need;
    void second(int j,int b,U word,U opt){
        if(j==(int)last.size()){
            suffix[b].push_back({word,opt});return;
        }
        int v=last[j];
        for(int i=0;i<a[v].n;i++){
            int t=b+a[v].cost[i];
            if(t<=budget)second(j+1,t,add(word,a[v].image[i]),opt|(U(i)<<(2*j)));
        }
    }
    // One 64-bit mask per block of suffix assignments, indexed by a group
    // of four pivot digits. Levels 0,1,2 keep costs bounded by the level.
    // Level 3 checks forbidden positions only.
    struct Sets{
        vector<U> b[4][256];
        bool active[4]{};
    };
    Sets table[5];
    void pre(){
        suffix.resize(budget+1);second(0,0,0,0);
        for(int c=0;c<=budget;c++){
            auto&v=suffix[c];
            lb[c]=bv.size();
            for(int j=0;j<(int)v.size();j+=64){
                Block m;
                m.start=j;m.amount=min(64,int(v.size())-j);
                for(int g=0;g<m.amount;g++){
                    U u=v[j+g].mask;
                    for(int p=0;p<R;p++){
                        int e=u&3;u>>=2;
                        for(int l=0;l<3;l++){
                            int k=pivotcost[p][(e+l)%3];
                            if(k==99)continue;
                            for(int i=min(3,k);i<4;i++)m.costmask[p][l][i]|=U(1)<<g;
                        }
                    }
                }
                bv.push_back(m);
            }
            ub[c]=bv.size();
        }
        for(int g=0;g<5;g++){
            int n=min(4,R-g*4);
            for(int k=0;k<4;k++){
                for(int p=g*4;p<g*4+n;p++)for(int l=0;l<3;l++){
                    int c=pivotcost[p][l];
                    if(c==99||(k<3&&c>k))table[g].active[k]=true;
                }
                if(!table[g].active[k])continue;
                for(int d=0;d<256;d++){
                    if(d>=(1<<2*n))break;
                    if((d&(d>>1))&85)continue;
                    auto &res=table[g].b[k][d];res.resize(bv.size());
                    for(int j=0;j<int(bv.size());j++){
                        U x=~U(0);
                        for(int l=0;l<n;l++)x&=bv[j].costmask[4*g+l][(d>>(2*l))&3][k];
                        res[j]=x;
                    }
                }
            }
        }
    }
    const U* ptr[4][5];int nsel[4]{};
    inline void join(int room,U word){
        ++visit;
        for(int j=0;j<=min(3,room);j++){
            int t=0;
            for(int g=0;g<5;g++)if(table[g].active[j])
                ptr[j][t++]=table[g].b[j][(word>>(8*g))&255].data();
            nsel[j]=t;
        }
        for(int c=room;c>=0;c--){
            need=room-c;
            int level=min(3,need);
            auto&a=suffix[c];
            if(a.empty())continue;
            full+=a.size();
            int cnt=nsel[level];
            if(a.size()<=8||!cnt){
                for(auto z:a)match(add(word,z.mask),z.options);
                continue;
            }
            auto col=ptr[level];
            for(int t=lb[c];t<ub[c];t++){
                U k=col[0][t];
                if(cnt>1)k&=col[1][t];
                if(cnt>2)k&=col[2][t];
                if(cnt>3)k&=col[3][t];
                if(cnt>4)k&=col[4][t];
                if(!k)continue;
                int offset=bv[t].start;
                for(;k;k&=k-1){
                    auto&z=a[offset+__builtin_ctzll(k)];
                    match(add(word,z.mask),z.options);
                }
            }
        }
    }
    void prefix(int j,int room,U word,bool same){
        if(j==(int)first.size()){join(room,word);return;}
        int i=first[j];
        for(int k=0;k<a[i].n;k++){
            int b=room-a[i].cost[k];if(b<0)continue;
            choice[i]=k;
            bool equal=same;
            if(same&&j<3*ncycle&&j%3==2){
                int x=choice[first[j-2]],y=choice[first[j-1]];
                if(x>y||x>k||(x==k&&x!=y))continue;
                equal=(x==y&&y==k);
            }
            prefix(j+1,b,add(word,a[i].image[k]),equal);
        }
    }
    void run(int i,int width){
        tag=i;suffix_width=width;
        build();
        for(int i=0;i<N;i++)vals[i]=a[i].value[0];
        pre();
        prefix(0,budget,init,true);
        cout<<"result "<<i<<" "<<budget<<" "<<ncycle<<" "<<first.size()<<" "<<last.size()
            <<" "<<bv.size()<<" "<<visit<<" "<<full<<" "<<good<<" "<<check<<" "<<ext<<" "<<found<<endl;
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int i,width=argc<2?48000:atoi(argv[1]);
    while(cin>>i){
        auto t=clock();
        Scan q;q.run(i,width);
        cerr<<i<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
}
