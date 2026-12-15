// Complete graph or common-10 lifts of specified margins at 9 and 111.
// Input: cosine table then the two projections of each row.
// Use --graph g side first last direct to emit a graph slice (g=1,2).
// With --graph g 2 append the two length-prefixed survivor lists to stdin.
#include <algorithm>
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
static bool direct=false;
static bool ledger=false;
static int graph=0;            // (r,j) -> ((1+3*graph)r,10j)
static bool emit_only=false;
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
    void emit(const Mask& neg){
        Block a{};
        a.neg=neg;
        for(int i=t;i<333;i+=3){
            int x=sign(neg,i);
            for(int k=0,d=1;k<12;k++,d=d*2%37)
                for(int r=0;r<3;r++)a.f[k][r]+=x*cs[((37+9*d)*i+111*r)%333];
        }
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
    void moving(){
        // For t=1,2 every orbit off the center is a 3-cycle
        // on the row indices, so the row sums follow from the margin.
        // At t=1 normalize the first mixed orbit by decimating r.
        bool fixed=false;
        for(int h=0;h<13;h++){
            letters[h].clear();
            int j=h?((1<<(h-1))%37):0;
            int z=small[crt(t,j)%111];
            if(!h)require(abs(z)==3);
            for(int a:{-1,1})for(int b:{-1,1})for(int c:{-1,1}){
                if(a+b+c!=z)continue;
                if(t==1 && !fixed && abs(z)==1 && a!=-z)continue;
                Mask neg{};
                Triple u{a,b,c};
                for(int k=0;k<3;k++)for(int v=0,w=j;v<3;v++,w=w*10%37){
                    int r=t+3*((k+v*graph*t)%3),i=crt(r,w);
                    require(small[i%111]==z);
                    if(u[k]<0)neg[i/64]|=U(1)<<(i%64);
                }
                letters[h].push_back({Triple{},neg});
            }
            if(abs(z)==1)fixed=true;
        }
        if(t==1)require(fixed);
        list(0,Triple{},Mask{});
    }
    void init(){
        for(int& i:nine)require(bool(cin>>i));
        for(int& i:small)require(bool(cin>>i));
        for(t=0;t<3;t++){
            if(graph&&t){moving();continue;}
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
        require(v==sign(a,crt(i*(1+3*graph),i*10)));
        n[i%9]+=v;m[i%111]+=v;
    }
    for(int i=0;i<9;i++)require(n[i]==rows[which].nine[i]);
    for(int i=0;i<111;i++)require(m[i]==rows[which].small[i]);
}
static U key(const Mask& a,bool complement,bool test){
    U res=0;
    for(int s=1;s<=8;++s){
        int n=0;
        for(int j=0;j<5;j++)n+=__builtin_popcountll(a[j]&((a[j]>>s)|(a[j+1]<<(64-s))));
        n+=__builtin_popcountll(a[5]&((a[5]>>s)|(a[0]<<(13-s))));
        if(test){
            int ref=0;
            for(int i=0;i<333;i++)ref+=(sign(a,i)<0 && sign(a,(i+s)%333)<0);
            require(n==ref);
        }
        res=(res<<8)|((complement?165-n:n)&255);
    }
    return res;
}
struct Record {U value; Triple ids;};
static vector<Record> table;
static U checked=0,accepted=0;
static void join(const Record& h,const Mask& b,const Triple& ids){
    ++checked;
    Mask a=merge(0,h.ids);
    for(int s=0;s<333;++s){
        int q=0;
        for(int i=0;i<333;++i)q+=sign(a,i)*sign(a,(i+s)%333)+sign(b,i)*sign(b,(i+s)%333);
        if(q!=(s?-2:666)){
            if(ledger){
                cout<<"reject";
                for(int t:h.ids)cout<<" "<<t;
                for(int t:ids)cout<<" "<<t;
                cout<<" "<<s<<" "<<q<<"\n";
            }
            return;
        }
    }
    ++accepted;
    cout<<"solution\n";
    for(auto& row:{a,b}){
        for(int i=0;i<333;++i)cout<<(sign(row,i)>0?'+':'-');
        cout<<'\n';
    }
    cout.flush();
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
                int num=-a-2*b;
                int lo=(num-(num<0?2*step-1:0))/(2*step),up=lo+1;
                while(lo>=-r && mag(a,b+step*lo)<=lim)--lo;
                while(up<=r && mag(a,b+step*up)<=lim)++up;
                if(lo+1>=up)continue;
                require(lo+1>=-r && up<=r+1);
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
        if(emit_only){
            cout<<x[0]<<" "<<x[1]<<" "<<x[2]<<"\n";
            return;
        }
        U h=key(bits,side,test);
        if(!side)table.push_back({h,x});
        else{
            auto it=lower_bound(table.begin(),table.end(),h,[](const Record& r,U val){return r.value<val;});
            while(it!=table.end() && it->value==h){join(*it,bits,x);++it;}
        }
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
        for(int i=first;i<min(na,last);++i)for(int j=0;j<nb;++j){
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
static int graph_main(int argc,char** argv);
int main(int argc,char** argv){
    if(argc>=2 && string(argv[1])=="--graph")return graph_main(argc,argv);
    if(argc==2 && string(argv[1])=="--ledger")ledger=true;
    else if(argc!=1&&argc!=4)return 1;
    if(argc==4){first=atoi(argv[1]);last=atoi(argv[2]);direct=atoi(argv[3])!=0;}
    int cut;require(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)require(bool(cin>>x)&&abs(x)<=1000000);
    for(auto& p:rows)p.init();
    Screen().run(0);
    sort(table.begin(),table.end(),[](const Record&a,const Record&b){return a.value<b.value;});
    Screen().run(1);
    cout<<"joined "<<checked<<" accepted "<<accepted<<endl;
}

// Join two complete survivor lists, restoring the three relative
// decimations on r. Only a common r-decimation is an LP symmetry.
static U graph_key(const Mask& a,bool complement){
    U out=0;
    for(int s=1;s<=12;s++){
        int n=0;
        for(int j=0;j<5;j++)n+=__builtin_popcountll(a[j]&((a[j]>>s)|(a[j+1]<<(64-s))));
        n+=__builtin_popcountll(a[5]&((a[5]>>s)|(a[0]<<(13-s))));
        out=out*0x9e3779b97f4a7c15ULL+U(complement?165-n:n);
    }
    return out;
}
static Mask relative(const Mask& a,int k){
    Mask b{};
    for(int i=0;i<333;i++)if(sign(a,i)<0){
        int j=(i*(1+111*k))%333;
        b[j/64]|=U(1)<<(j%64);
    }
    return b;
}
static int graph_main(int argc,char** argv){
    require(argc==4||argc==7);
    graph=atoi(argv[2]);require(graph==1||graph==2);
    int mode=atoi(argv[3]);
    int cut;require(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)require(bool(cin>>x)&&abs(x)<=1000000);
    for(auto& p:rows)p.init();
    if(mode==0||mode==1){
        require(argc==7);emit_only=true;
        first=atoi(argv[4]);last=atoi(argv[5]);direct=atoi(argv[6])==1;
        require(0<=first&&first<last);
        Screen().run(mode);
        return 0;
    }
    require(mode==2&&argc==4);
    ledger=true;
    for(int s=0;s<2;s++){
        int size;require(bool(cin>>size)&&size>=0);
        for(int k=0;k<size;k++){
            Triple code;
            for(int t=0;t<3;t++)require(bool(cin>>code[t])&&code[t]>=0&&code[t]<int(rows[s].sets[t].size()));
            auto w=merge(s,code);
            if(!(k&(k-1)))audit(s,w);
            if(!s)table.push_back({graph_key(w,false),code});
            else for(int r=0;r<3;r++){
                Mask b=relative(w,r);
                U h=graph_key(b,true);
                auto it=lower_bound(table.begin(),table.end(),h,[](const Record& z,U v){return z.value<v;});
                while(it!=table.end()&&it->value==h){
                    cout<<"relative "<<r<<"\n";join(*it,b,code);++it;
                }
            }
        }
        if(!s)sort(table.begin(),table.end(),[](const Record&a,const Record&b){return a.value<b.value;});
    }
    cout<<"joined "<<checked<<" accepted "<<accepted<<endl;
    return 0;
}
