// Independent reflection test. Use positions in Z/111 throughout,
// otherwise letting the index t run over the residues modulo 3.
// All equations for this test are obtained by evaluating ordinary
// cyclic correlations, followed by finite differences in F_3.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;

using Line=array<int,111>;
using Column=array<int,3>;
using V=array<int,37>;
using Row=array<int,38>;
using Eq=vector<Row>;
using I=int64_t;
using U=uint64_t;

int at(int j,int t){return (75*j+37*t)%111;}
int rem(int x){int r=x%3;return r<0?r+3:r;}
int corr(const Line& a,int k){
    int d=0;
    for(int i=0;i<111-k;i++)d+=a[i]*a[k+i];
    for(int i=111-k;i<111;i++)d+=a[i]*a[k+i-111];
    return d;
}
Line plusline(Line x,const Line& y,int s=1){
    for(int i=0;i<111;i++)x[i]+=s*y[i];
    return x;
}
// Compute the skew differences for A and B at the eighteen lags.
V skew(const Line& x,const Line& y){
    V v{};
    for(int r=0;r<2;r++){
        Line a=plusline(y,x,r?-1:1);
        for(int j=1;j<=18;j++)v[18*r+j-1]=corr(a,at(j,1))-corr(a,at(j,2));
    }
    for(int i=0;i<37;i++)v[36]+=y[at(i,0)]-y[at(i,1)];
    return v;
}
V same_row(const Line& x,const Line& y){
    V v{};
    for(int j=0;j<=18;j++)v[j]=corr(x,at(j,0))+corr(y,at(j,0))-334*(j==0)+3;
    return v;
}
// The base for Y has Y_2=0 mod 3. Vary Y_0-Y_1 first and then
// vary Y_2 by adding equal increments to the three entries.
Line origin(const V& m){
    Line y{};
    for(int j=0;j<37;j++)y[at(j,0)]=y[at(j,1)]=-m[j];
    return y;
}
Line shift_line(Line y,int j,int kind,int c){
    if(kind){for(int t=0;t<3;t++)y[at(j,t)]+=c;}
    else{y[at(j,0)]-=c;y[at(j,1)]+=c;}
    return y;
}
Eq matrix(const Line& x,const Line& y,int kind){
    auto test=kind?same_row:skew;
    V z=test(x,y);
    Eq a(kind?19:37);
    for(int j=0;j<37;j++){
        auto v=test(x,shift_line(y,j,kind,1));
        for(int i=0;i<int(a.size());i++)a[i][j]=rem(v[i]-z[i]);
    }
    return a;
}
// Forward elimination. Start at the most permissive columns. Return
// the pivot list followed by the nonpivot columns for back substitution.
V reduce(Eq& a,V order,V rhs){
    int m=(int)a.size(),n=0;
    for(int i=0;i<m;i++)a[i][37]=rem(-rhs[i]);
    for(int j=0;j<37&&n<m;j++){
        int p=n,c=order[j];
        while(p<m&&a[p][c]==0)++p;
        if(p==m)continue;
        swap(order[n],order[j]);swap(a[p],a[n]);
        int t=a[n][c];
        if(t==2)for(int& q:a[n])q=rem(q*2);
        for(int i=n+1;i<m;i++){
            int b=a[i][c];if(!b)continue;
            for(int k=0;k<=37;k++)a[i][k]=rem(a[i][k]-b*a[n][k]);
        }
        ++n;
    }
    assert(n==m);
    return order;
}
V fill_in(const Eq& a,V order,V free,bool constant){
    for(int i=int(a.size())-1;i>=0;i--){
        int b=constant?a[i][37]:0;
        for(int k=i+1;k<37;k++)b-=free[order[k]]*a[i][order[k]];
        free[order[i]]=rem(b);
    }
    return free;
}
V natural(){
    V a{};
    for(int i=0;i<37;i++)a[i]=i;
    return a;
}

struct Tally{
    I shapes=0,rows=0,empty=0,assign=0,weight=0,exact=0,found=0;
    void report(int k){
        cout<<"case "<<k<<" 2 "<<shapes<<" "<<rows<<" "<<empty<<" 0 "
            <<assign<<" "<<weight<<" "<<exact<<" "<<found<<endl;
    }
};
struct Cell{
    int e=0;
    vector<Column> options;
};
// Pack each residue into three bits. The largest unreduced sum is four.
constexpr U unit=((U(1)<<57)-1)/7;
U merge3(U a,U b){
    U u=a+b;
    U carry=((u>>2)|((u>>1)&u))&unit;
    return u-3*carry;
}
struct Short{
    U pivots=0,free=0;
    int energy=0;
};
struct Search{
    Tally* out;
    Line x,y;
    Column total;
    V m,v,order,choice{};
    Eq coeff;
    Cell local[37][3];
    int sizes[37]{};
    // Table for the energy of each block of three pivot positions.
    int score[7][512]{};
    int active[37]{},depth=0;
    void verify(){
        ++out->exact;
        Line a=plusline(y,x),b=plusline(y,x,-1);
        for(int k=1;k<=110;k++)
            if(corr(a,k)+corr(b,k)!=-6)return;
        assert(corr(a,0)+corr(b,0)==662);
        ++out->found;cout<<"candidate";
        for(const Line& w:{a,b})for(int i:w)cout<<" "<<i;
        cout<<endl;
    }
    void extend(int h,Column goal){
        if(h==depth){if(goal==Column{})verify();return;}
        int j=active[h];
        for(auto q:local[j][choice[j]].options){
            Column g=goal;
            for(int t=0;t<3;t++){g[t]-=q[t];y[at(j,t)]=q[t];}
            extend(h+1,g);
        }
    }
    void translate(U p,U f){
        out->weight++;depth=0;
        int e=0;
        Column want=total;
        for(int i=0;i<37;i++){
            int j=order[i];
            int c=(i<19?p>>(3*i):f>>(3*(i-19)))&7;
            assert(c<=2);
            choice[j]=c;
            auto& letter=local[j][c];
            assert(!letter.options.empty());e+=letter.e;
            if(letter.options.size()>1)active[depth++]=j;
            else for(int t=0;t<3;t++){
                y[at(j,t)]=letter.options[0][t];
                want[t]-=y[at(j,t)];
            }
        }
        assert(e==331);
        extend(0,want);
    }
    static U pack(const V& a,const V& perm){
        U u=0;
        for(int i=0;i<19;i++)u|=U(a[perm[i]])<<(3*i);
        return u;
    }
    // A test that uses the two signs directly. We choose a column
    // for the first sign word, then the second is forced by x.
    bool build(int j){
        for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
            Column w={a,b,c},z{};
            bool ok=true;
            int e=0;
            for(int t=0;t<3;t++){
                int h=x[at(j,t)];
                z[t]=w[t]-h;
                int g=w[t]-2*h;
                if(g>3||g< -3)ok=false;
                e+=z[t]*z[t]+h*h;
            }
            if(!ok||z[0]+z[1]+z[2]!=m[j]||rem(z[0]-z[1])!=v[j])continue;
            auto& r=local[j][rem(z[2])];
            if(r.options.empty()){r.e=e;sizes[j]++;}
            assert(r.e==e);
            r.options.push_back(z);
        }
        return sizes[j]!=0;
    }
    void run(){
        for(int j=0;j<37;j++)if(!build(j)){out->empty++;return;}
        V ord=natural();
        stable_sort(ord.begin(),ord.end(),[this](int a,int b){return sizes[a]>sizes[b];});
        order=reduce(coeff,ord,same_row(x,y));
        for(int i=0;i<7;i++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
            Column q={a,b,c};
            int e=0;
            for(int t=0;t<3&&3*i+t<19;t++){
                auto& cell=local[order[3*i+t]][q[t]];
                e+=cell.options.empty()?1000:cell.e;
            }
            score[i][a+8*b+64*c]=e;
        }
        vector<Short> left(1),right(1);
        left[0].pivots=pack(fill_in(coeff,order,V{},true),order);
        for(int i=19;i<37;i++){
            auto& table=i%2?left:right;
            int j=order[i];
            vector<Short> w;
            w.reserve(table.size()*sizes[j]);
            for(int c=0;c<3;c++)if(!local[j][c].options.empty()){
                V d{};d[j]=c;
                U k=pack(fill_in(coeff,order,d,false),order);
                U f=U(c)<<(3*(i-19));
                int e=local[j][c].e;
                for(auto& s:table)w.push_back({merge3(s.pivots,k),s.free|f,s.energy+e});
            }
            table.swap(w);
        }
        out->assign+=left.size()*right.size();
        for(auto& l:left)for(auto& r:right){
            U k=merge3(l.pivots,r.pivots);
            int e=l.energy+r.energy;
            for(int i=0;i<7;i++)e+=score[i][k>>(9*i)&511];
            if(e==331)translate(k,l.free|r.free);
        }
    }
};

struct Explore{
    V m,n;
    Tally counts;
    Line x{},base;
    Eq skewmat,qmat;
    Column xsum{};
    // For each X, try row totals of A. At row length 111 each
    // total is odd. B has the same total minus twice the X total.
    void process(){
        V f=skew(x,base);
        bool hit=false;
        for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
            Column h={a,b,1-a-b},goal{};
            int e=0;
            for(int t=0;t<3;t++){
                goal[t]=h[t]-xsum[t];
                int z=h[t]-2*xsum[t];
                e+=h[t]*h[t]+z*z;
            }
            if(e!=446)continue;
            ++counts.rows;hit=true;
            V rhs=f;
            rhs[36]-=goal[0]-goal[1];
            auto eq=skewmat;
            V p=reduce(eq,natural(),rhs);
            V v=fill_in(eq,p,V{},true);
            Line y=base;
            for(int j=0;j<37;j++)y=shift_line(y,j,0,v[j]);
            V test=skew(x,y);
            test[36]-=goal[0]-goal[1];
            for(int a:test)assert(rem(a)==0);
            Search search{&counts,x,y,goal,m,v,{}, {},qmat};
            search.run();
        }
        if(hit)counts.shapes++;
    }
    // Insert each nonzero column as a weak composition, in column
    // order. Equal row prefixes can be ordered by their new entries.
    void generate(int j,bool eq01,bool eq12){
        while(j<37&&!n[j])++j;
        if(j==37){process();return;}
        int size=abs(n[j]),s=n[j]<0?-1:1;
        for(int u=0;u<=size;u++)for(int v=0;u+v<=size;v++){
            Column c={s*u,s*v,s*(size-u-v)};
            if((eq01&&c[0]<c[1])||(eq12&&c[1]<c[2]))continue;
            for(int t=0;t<3;t++){x[at(j,t)]=c[t];xsum[t]+=c[t];}
            generate(j+1,eq01&&c[0]==c[1],eq12&&c[1]==c[2]);
            for(int t=0;t<3;t++)xsum[t]-=c[t];
        }
    }
    void run(int label){
        Line z{};
        for(int j=0;j<37;j++)z[at(j,0)]=n[j];
        base=origin(m);
        skewmat=matrix(z,base,0);
        qmat=matrix(z,base,1);
        generate(0,true,true);
        counts.report(label);
    }
};
int main(){
    int k;
    while(cin>>k){
        Explore E{};
        for(int j=0;j<8;j++){int t;cin>>t;assert(t>=0&&t<37);E.n[t]+=j<4?1:-1;}
        for(auto& a:E.m)cin>>a;
        assert(cin);E.run(k);
        cerr<<k<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
