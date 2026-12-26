// Independent interpolation and full-lag test of invariant 111 projections.
// Input here is identical to circle_partner.cpp, except that the supplied
// totals are checked against an independent derivation from the first row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,111>;
using Triple=array<int,3>;
using Digits=array<int,12>;
using Syn=array<int,7>;
using Count=uint64_t;

static void check(bool good){
    if(!good){cerr<<"interpolation check failed\n";exit(2);}
}
static int mod(int a){return (a%3+3)%3;}
static int cl[37],lag[12];
static void start(){
    cl[0]=12;
    for(int j=0,r=1;j<36;j++,r=(2*r)%37){
        cl[r]=j%12;
        if(j<12){
            int k=r;
            while(k%3!=1)k+=37;
            lag[j]=k;
        }
    }
}
static int corr(const Row& a,int s){
    int r=0;
    for(int i=0;i<111-s;i++)r+=a[i]*a[i+s];
    for(int i=111-s;i<111;i++)r+=a[i]*a[i+s-111];
    return r;
}

// Ternary fiber computation by table extension, without row reduction.
// Distinguish columns that enlarge the image from those in the span.
static int number(const Syn& x){
    int u=0;
    for(int y:x)u=3*u+y;
    return u;
}
static Syn add(const Syn& a,const Syn& b){
    Syn v;
    for(int j=0;j<7;j++)v[j]=(a[j]+b[j])%3;
    return v;
}
struct Item{
    Syn value;
    Digits x;
};
struct Fibers{
    vector<Item> basis={Item{}},other={Item{}};
    // offset by one so zero means absent
    array<int,2187> index{};
    int rank=0;
    Fibers(){index[0]=1;}
    void insert(int i,Syn image){
        bool independent=index[number(image)]==0;
        if(independent)rank++;
        auto& group=independent?basis:other;
        int n=int(group.size());
        for(int t=0;t<n;t++){
            Item a=group[t];
            for(int v:{1,2}){
                a.value=add(a.value,image);
                a.x[i]=v;
                group.push_back(a);
                if(independent){
                    int z=number(a.value);
                    check(!index[z]);
                    index[z]=int(group.size());
                }
            }
        }
    }
    template<class F>void zero(const Syn& base,F fn)const{
        Syn b;
        for(int j=0;j<7;j++)b[j]=6-base[j];
        for(auto& a:other){
            Syn r;
            for(int j=0;j<7;j++)r[j]=(b[j]-a.value[j])%3;
            int h=index[number(r)];
            if(!h)continue;
            Digits x;
            for(int j=0;j<12;j++)x[j]=basis[h-1].x[j]+a.x[j];
            fn(x);
        }
    }
};

struct Type{
    vector<Triple> lifts;
    int threes=0;
};
struct Trial{
    Row A{};
    int id=0,required=0,margin[13]{},first[12]{};
    set<Triple> totals;
    Type data[12][3][3];
    const Type *use[12]{};
    array<Triple,13> B{};
    Count counts[6]{};
    void read(){
        string str;check(bool(cin>>str)&&str.size()==111);
        for(int i=0;i<111;i++){
            check('0'<=str[i]&&str[i]<='3');
            A[i]=2*(str[i]-'0')-3;
        }
        int size=0;
        for(int& m:margin){
            check(bool(cin>>m)&&abs(m)<=9&&m%2);
            size+=m;
        }
        check(3*size-2*margin[12]==1 && mod(margin[12])==1);
        int total;check(bool(cin>>total) && 1<=total && total<=2);
        for(int i=0;i<total;i++){
            Triple y;for(int& a:y)check(bool(cin>>a));
            check(totals.insert(y).second);
        }
    }
    void prepare(){
        Triple sums{};
        for(int i=0;i<111;i++)sums[i%3]+=A[i];
        int e=446;
        for(int x:sums)e-=x*x;
        set<Triple> need;
        for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
            int c=1-a-b;
            if(a*a+b*b+c*c!=e || mod(a)!=1)continue;
            check(b%3==0 && c%3==0 && mod((a-1)/3)==1);
            need.insert({a,b,c});
        }
        check(need==totals);
        int diff=662-corr(A,0)-127;
        check(diff>=0 && diff%24==0);
        required=diff/24;
        for(int j=0;j<12;j++){
            first[j]=corr(A,lag[j]);
            for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2){
                int c=margin[j]-a-b;
                if(abs(c)>3)continue;
                int v=mod(b-c),q=mod(a-margin[j]);
                auto& t=data[j][v][q];
                int n=(abs(a)==3)+(abs(b)==3)+(abs(c)==3);
                check(t.lifts.empty()||t.threes==n);
                t.lifts.push_back({a,b,c});
                t.threes=n;
            }
        }
    }
    // At a noncentral orbit put (m+q, q-v, q+v) mod 3.
    // Directly evaluate the six differences and the six sums at
    // opposite nonzero orbits, then append the central total equation.
    pair<Syn,Syn> evaluate(const Digits& v,const Digits& q)const{
        Triple t[13]{};
        int g=-1;
        for(int j=0;j<12;j++){
            t[j]={margin[j]+q[j],q[j]-v[j],q[j]+v[j]};
            g+=margin[j]+q[j];
        }
        t[12][0]=1;
        Row w;
        for(int i=0;i<111;i++)w[i]=t[cl[i%37]][i%3];
        Syn x{},y{};
        for(int i=0;i<6;i++){
            int u=corr(w,lag[i])+first[i];
            int h=corr(w,lag[i+6])+first[i+6];
            x[i]=mod(u-h);y[i]=mod(u+h);
        }
        y[6]=mod(g);
        return {x,y};
    }
    void exact(int j,Triple noncentral){
        if(j<12){
            for(auto a:use[j]->lifts){
                B[j]=a;
                Triple t=noncentral;
                for(int l=0;l<3;l++)t[l]+=3*a[l];
                exact(j+1,t);
            }
            return;
        }
        for(auto goal:totals){
            for(int h=0;h<3;h++)B[12][h]=goal[h]-noncentral[h];
            if(B[12][0]!=1 || abs(B[12][1])!=3 || abs(B[12][2])!=3)continue;
            check(1+B[12][1]+B[12][2]==margin[12]);
            counts[4]++;
            Row y;
            for(int i=0;i<111;i++)y[i]=B[cl[i%37]][i%3];
            check(corr(A,0)+corr(y,0)==662);
            bool good=true;
            for(int s=1;s<=55;s++)if(corr(A,s)+corr(y,s)!=-6){good=false;break;}
            if(!good)continue;
            counts[5]++;
            cout<<"pair "<<id<<" ";for(int a:y)cout<<(a+3)/2;cout<<"\n";
        }
    }
    void check_q(const Digits& v,const Digits& q){
        counts[1]++;
        int w=0;
        for(int i=0;i<12;i++){
            auto& t=data[i][v[i]][q[i]];
            if(t.lifts.empty())return;
            use[i]=&t;w+=t.threes;
        }
        counts[2]++;
        if(w!=required)return;
        counts[3]++;
        exact(0,{});
    }
    void run(){
        prepare();
        Fibers U,V;
        auto [x0,y0]=evaluate({},{});
        for(int j=11;j>=0;j--){
            Digits a{};a[j]=1;
            auto x=evaluate(a,{}).first;
            auto [fixed,y]=evaluate({},a);
            check(fixed==x0);
            for(int i=0;i<7;i++){
                x[i]=mod(x[i]-x0[i]);
                y[i]=mod(y[i]-y0[i]);
            }
            U.insert(j,x);V.insert(j,y);
        }
        U.zero(x0,[&](const Digits& v){
            counts[0]++;
            auto val=evaluate(v,{});
            check(val.first==Syn{});
            V.zero(val.second,[&](const Digits& q){check_q(v,q);});
        });
        cout<<"tested "<<id<<" "<<required<<" "<<U.rank<<" "<<V.rank;
        for(Count z:counts)cout<<" "<<z;
        cout<<"\n";
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);start();
    int id;
    while(cin>>id){
        Trial q;
        q.id=id;q.read();q.run();
    }
    check(cin.eof());
}
