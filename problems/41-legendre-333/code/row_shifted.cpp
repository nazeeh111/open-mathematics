// Lifting cyclic row templates with possibly different centers on the two sides.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Duo=array<U,2>;
using R=array<int,18>;
using Vec=array<int,9>;
using Eq=array<int,8>;
static int mod(int x){int z=x%37;return z<0?z+37:z;}
static int add9(int i,int d){return i/9*9+(i+9+d)%9;}
static int mulinv(int x){for(int i=1;i<37;i++)if(mod(i*x)==1)return i;abort();}
static int inverse[37],weight[6]={1,1,5,11,11,13};
static int rcp[6];
static void need(bool b){if(!b){cerr<<"invariant failed\n";exit(2);}}
static U scale(U x,int s){
    U y=0;
    while(x){
        int i=__builtin_ctzll(x);x&=x-1;
        y|=U(1)<<mod(s*i);
    }
    return y;
}
static int moment(U x,int d){
    int s=0;
    for(int j=0;j<37;j++)if(x>>j&1){
        int t=1;for(int k=0;k<d;k++)t=mod(t*j);
        s+=t;
    }
    return mod(-2*s);
}
struct Item{Duo masks;int next;};
constexpr int Q=37*37*37;
struct Bucket{
    vector<Item> items;
    int start[Q]{};
    void insert(int k,Duo z){
        items.push_back({z,start[k]});
        start[k]=int(items.size());
    }
};
static Bucket cat[3][37];
static int code(int x,int y,int t){return (x*37+y)*37+t;}
static int quartic[3][37];
static void init(istream& f){
    for(int i=1;i<37;i++)inverse[i]=mulinv(i);
    for(int i=0;i<6;i++)rcp[i]=mulinv(weight[i]*weight[i]);
    for(int i=0;i<3;i++){
        string l;int g,n;need(bool(f>>l>>g>>n)&&l=="catalogue"&&i==g);
        int a=weight[2*i],b=weight[2*i+1];
        for(int s=0;s<37;s++)quartic[i][s]=mod(-3*s*s*(rcp[2*i]+rcp[2*i+1]));
        set<Duo> visited;
        for(int j=0;j<n;j++){
            U x,y;need(bool(f>>x>>y));
            for(int r=0;r<(i?1:2);r++){
                for(int h=1;h<37;h++)for(int sign:{1,-1}){
                    U v=scale(x,h),w=scale(y,h*sign);
                    if(!visited.insert({v,w}).second)continue;
                    need(!moment(v,1)&&!moment(w,1));
                    int s=mod(moment(v,2)*a);
                    need(mod(s+moment(w,2)*b)==0);
                    int k=mod(moment(v,4)*a);
                    need(mod(k+moment(w,4)*b)==quartic[i][s]);
                    int h0=mod(moment(v,3)*inverse[a]),h1=mod(moment(w,3)*inverse[b]);
                    cat[i][s].insert(code(h0,h1,k),{v,w});
                }
                swap(x,y);
            }
        }
        cerr<<"loaded "<<i<<" "<<visited.size()<<endl;
    }
}
struct Stats{
    U tried,fail,ranks[10],pot,hit,exact,words,non;
};
static Stats tally;
static R profiles[6],t,c,w,o;
static int m,tag[3],order[9];
static Eq target;
static Bucket* choices[3];
static vector<int> occ[6];
struct Signed{Eq data;int pattern;};
static vector<Signed> columns[9];
static int which[6];
static void verify(const U* masks){
    int u[2][333],sum[2]{};
    for(int i=0;i<18;i++){
        int k=t[i],a=i/9;
        int x=0;
        for(int j=0;j<37;j++){
            int z=(masks[k]>>mod(o[i]*(j-c[i]))&1)?-1:1;
            if(w[i]<0)z=-z;
            u[a][(37*(i%9)+297*j)%333]=z;
            x+=z;
        }
        need(x==w[i]);sum[a]+=x;
    }
    need(sum[0]==1&&sum[1]==1);
    tally.words++;
    for(int s=1;s<333;s++){
        int v=0;for(auto& row:u)for(int i=0;i<333;i++)v+=row[i]*row[(i+s)%333];
        if(v!=-2)return;
    }
    cout<<"solution\n";
    for(auto& row:u){
        for(int x:row)cout<<(x==-1?'-':'+');
        cout<<endl;
    }
    exit(9);
}
static void realize(int j,int* head,U* masks){
    if(j==m){verify(masks);return;}
    Bucket& b=*choices[j];
    for(int k=head[j];k>0;){
        auto& it=b.items[k-1];
        masks[2*j]=it.masks[0];masks[2*j+1]=it.masks[1];
        realize(j+1,head,masks);
        k=it.next;
    }
}
static void witness(int* head){
    tally.exact++;
    for(int l=0;l<2*m;l++){
        auto& group=occ[l];
        for(int i=0;i<int(group.size());i++)
            o[group[i]]=(which[l]>>i&1)?-1:1;
    }
    U masks[6]{};
    realize(0,head,masks);
}
// The first 2m coordinates of a vector are normalized third moments.
// The final m are the first templates' unnormalized fourth products.
static bool locate(int k,const Vec& a,int& h){
    h=choices[k]->start[code(a[k*2],a[k*2+1],a[2*m+k])];return h!=0;
}
static void scan(Vec a,const Vec* directions,int left){
    if(!left){
        tally.pot++;
        int head[3];
        for(int k=m-1;k>=0;k--)if(!locate(k,a,head[k]))return;
        witness(head);return;
    }
    const Vec& v=directions[left-1];
    if(left>1){
        for(int r=0;r<37;r++){
            scan(a,directions,left-1);
            for(int j=0;j<3*m;j++)a[j]=mod(a[j]+v[j]);
        }
        return;
    }
    tally.pot+=37;
    int f=2*m-2,g=2*m-1,h=3*m-1;
    int x=a[f],y=a[g],z=a[h];
    auto advance=[](int q,int d){q+=d;return q>=37?q-37:q;};
    const int* filter=choices[m-1]->start;
    for(int r=0;r<37;r++){
        if(int b=filter[code(x,y,z)]){
            int head[3];head[m-1]=b;
            bool ok=true;
            for(int k=m-2;k>=0;k--){
                int l=2*k,u=2*m+k;
                int p=code(mod(a[l]+v[l]*r),mod(a[l+1]+v[l+1]*r),mod(a[u]+v[u]*r));
                if(!(head[k]=choices[k]->start[p])){ok=false;break;}
            }
            if(ok)witness(head);
        }
        x=advance(x,v[f]);y=advance(y,v[g]);z=advance(z,v[h]);
    }
}
struct Basis{Eq q;Vec id;int pivot;};
static Basis basis[8];
static Vec dirs[9];
static void subtract(Eq& s, Vec& a, const Basis& b,int d){
    if(!d)return;
    for(int j=0;j<8;j++)s[j]=mod(s[j]+d*b.q[j]);
    for(int j=0;j<9;j++)a[j]=mod(a[j]+d*b.id[j]);
}
static void solve(int step,int rank,const Eq& residual,const Vec& answer){
    if(step==3*m){
        tally.tried++;
        if(residual!=Eq{}){tally.fail++;return;}
        int n=3*m-rank;
        tally.ranks[n]++;
        need(n<=4);
        scan(answer,dirs,n);return;
    }
    int k=order[step];
    for(auto& cur:columns[k]){
        Vec id{};id[k]=1;
        Eq s=cur.data;
        if(k<2*m)which[k]=cur.pattern;
        for(int l=0;l<rank;l++){
            auto& b=basis[l];
            int d=s[b.pivot];
            if(d)subtract(s,id,b,37-d);
        }
        int i=0;
        while(i<8&&!s[i])i++;
        if(i==8){
            dirs[step-rank]=id;
            solve(step+1,rank,residual,answer);
        }else{
            int u=inverse[s[i]];
            for(int& x:s)x=mod(x*u);
            for(int& x:id)x=mod(x*u);
            auto& row=basis[rank];row={s,id,i};
            int d=residual[i];
            if(!d){solve(step+1,rank+1,residual,answer);continue;}
            auto b=residual;
            auto a=answer;
            for(int h=0;h<8;h++)b[h]=mod(b[h]+(37-d)*s[h]);
            for(int h=0;h<9;h++)a[h]=mod(a[h]+d*id[h]);
            solve(step+1,rank+1,b,a);
        }
    }
}
static void one(istream& in){
    int w0;string tokens;need(bool(in>>w0>>tokens)&&w0>=0&&w0<6&&tokens.size()==18);
    w=profiles[w0];m=2+(w0>=4);
    for(auto& g:columns)g.clear();
    for(auto& v:occ)v.clear();
    for(int i=0;i<18;i++){
        t[i]=tokens[i]-'0';
        need(t[i]>=0&&t[i]<2*m&&abs(w[i])==weight[t[i]]);
        occ[t[i]].push_back(i);
        need(bool(in>>c[i])&&c[i]>=0&&c[i]<37);
    }
    for(int j=0;j<m;j++){
        need(bool(in>>tag[j])&&tag[j]>=0&&tag[j]<37);
        choices[j]=&cat[j][tag[j]];
        columns[2*m+j].push_back({{},0});
    }
    R second{},fourth{};
    for(int i=0;i<18;i++){
        int l=t[i],k=l/2;
        second[i]=mod((l&1?-1:1)*tag[k]*rcp[l]);
        fourth[i]=(l&1)?mod(quartic[k][tag[k]]*rcp[l]):0;
    }
    target=Eq{};
    Eq term[18]{};
    for(int l=0;l<4;l++){
        int a1=0,a2=0,a3=0,a4=0;
        for(int i=0;i<18;i++){
            int j=add9(i,l+1),d=mod(c[j]-c[i]),d2=mod(d*d),g=mod(w[i]*w[j]);
            a1+=g*d;
            a2+=g*(d2+second[i]+second[j]);
            a3+=g*(d2*d+3*d*(second[i]+second[j]));
            a4+=g*(d2*d2+6*d2*(second[i]+second[j])+6*second[i]*second[j]+fourth[i]+fourth[j]);
            for(int k:{i,j}){
                term[k][l]+=(k==j?g:-g);
                term[k][l+4]+=4*d*(k==j?g:-g);
                int u=t[k];
                columns[2*m+u/2][0].data[l+4]+=g*((u&1)?-1:1)*rcp[u];
            }
        }
        need(!mod(a1)&&!mod(a2));
        target[l]=mod(-a3);target[l+4]=mod(-a4);
    }
    int pos=0;
    for(int l=2*m;l<3*m;l++){
        for(int& t:columns[l][0].data)t=mod(t);
        order[pos++]=l;
    }
    for(int l=0;l<2*m;l++){
        auto& group=occ[l];need(!group.empty());
        order[pos++]=l;
        for(int g=0;g<1<<group.size();g+=2){
            Eq a{};
            for(int i=0;i<int(group.size());i++){
                for(int j=0;j<8;j++)a[j]+=(g>>i&1?-1:1)*term[group[i]][j];
            }
            for(int& x:a)x=mod(x);
            columns[l].push_back({a,g});
        }
    }
    sort(order+m,order+3*m,[](int i,int j){return columns[i].size()<columns[j].size();});
    auto b=tally.tried;
    solve(0,0,target,{});
    need(tally.tried-b==(U(1)<<(18-2*m)));
}
int main(int argc,char**argv){
    need(argc==3);
    ifstream input(argv[1]),catalog(argv[2]);
    for(auto& v:profiles)for(int& x:v)need(bool(input>>x));
    init(catalog);
    int lo,hi;
    while(cin>>lo>>hi){
        need(lo>=0&&lo<hi);
        auto tm=clock();tally=Stats{};
        for(int y=lo;y<hi;y++)one(cin);
        auto& t=tally;
        cout<<"work "<<lo<<" "<<hi<<" "<<t.tried<<" "<<t.fail;
        for(int i=0;i<=4;i++)cout<<" "<<t.ranks[i];
        cout<<" "<<t.pot<<" "<<t.exact<<" "<<t.words<<endl;
        cerr<<lo<<" "<<hi<<" "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
