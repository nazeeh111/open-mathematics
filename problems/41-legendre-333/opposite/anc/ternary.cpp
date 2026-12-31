// Projected words with at most four unequal opposite pairs.
// Real and imaginary digits in the ring with g^2 = -3 are checked
// separately modulo three, followed by integer tests at every lag.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;

#ifdef NDEBUG
#error Assertions are required
#endif
using W=uint64_t;
using M=uint32_t;
using Triple=array<int,3>;
using Row=array<int,37>;
static int mod(int i){ int k=i%3;return k<0?k+3:k; }
static int j37(int i){return (i+74)%37;}
static int sq(int x){return x*x;}
static int chi(int i){for(int a=1;a<37;a++)if(a*a%37==i)return 1;return 2;}
static int low(M q){assert(q);return __builtin_ctz(q);}
static M bit(int i){return M(1)<<i;}
static int size_of(M v){return __builtin_popcount(v);}
static W twice(M v){return W(v)|(W(v)<<32);}
static M nz(W v){return M(v|(v>>32));}
static W neg(W a){return (a<<32)|(a>>32);}
static W plus3(W a,W b){
    W x=a^b;
    return (x & ~neg(x))|neg(a&b);
}
static W digit(int j,int x=1){
    x=mod(x);
    return x ? W(1)<<(j+32*(x-1)):0;
}
static int at(W v,int j){return int((v>>j)&1)+2*int((v>>(32+j))&1);}
static W times3(int x,W b){return x==1?b:x==2?neg(b):0;}
static M const all=bit(19)-1,off=all-1;
static int anti(W v,int i){i=j37(i);return i<=18?at(v,i):-at(v,37-i);}
static Row conv(const Row &a,const Row& b){
    Row v{};
    for(int i=0;i<37;i++)for(int j=0;j<37;j++)v[(i+j)%37]+=a[i]*b[j];
    return v;
}
static int norm3(Triple v){return (sq(v[0]-v[1])+sq(v[1]-v[2])+sq(v[2]-v[0]))/2;}
static int sum3(Triple v){return v[0]+v[1]+v[2];}
static int delta(Triple v){return v[1]-v[2];}
static bool permit(int x,int y){return abs(x)+abs(y)<=3 && ((x+y)%2)!=0;}

struct Letter {Triple a,b;};
struct Group {
    int energy,d1,r1; // -1 for a free coordinate
    int slope;
    vector<Letter> letters[3][3];
};
struct Menu {
    vector<Group> options[3][3];
    void make(int m,Triple u,Triple v,bool common){
        // A column and its opposite have specified odd parts u,v.
        auto columns=[](int n,Triple y){
            vector<Triple> out;
            for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++){
                int c=n-a-b;
                if(permit(a,y[0])&&permit(b,y[1])&&permit(c,y[2]))out.push_back({a,b,c});
            }
            return out;
        };
        assert(m==3||m==-3);
        auto A=columns(m,u),B=columns(-m,v);
        for(auto a:A)for(auto b:B){
            if((delta(a)+delta(b))%3)continue;
            int d=mod(2*(delta(a)-delta(b)));
            int r=mod(2*(a[0]+b[0]));
            int x=mod(2*(2*m/3-a[0]+b[0]));
            int y=mod(2*((delta(a)+delta(b))/3));
            int f=norm3(a)+norm3(b);
            auto &L=options[d][r];
            auto h=find_if(L.begin(),L.end(),[f](const Group& g){return f==g.energy;});
            if(h==L.end()){L.push_back(Group{});h=--L.end();h->energy=f;}
            h->letters[x][y].push_back({a,b});
        }
        for(int d=0;d<3;d++)for(int r=0;r<3;r++){
            auto &L=options[d][r];
            sort(L.begin(),L.end(),[](auto& x,auto& y){return x.energy<y.energy;});
            assert(!L.empty() && L.size()<=2);
            for(auto &g:L){
                int mask=0;
                for(int i=0;i<3;i++)for(int j=0;j<3;j++){
                    if(g.letters[i][j].size()){
                        mask|=bit(3*i+j);g.d1=i;g.r1=j;
                    }
                }
                assert(size_of(mask)==1||size_of(mask)==3);
                if(size_of(mask)==3){
                    if(mask==(7<<(3*g.d1)))g.r1=-1;
                    else {
                        g.d1=-1;g.slope=mod(r*d);g.r1=0;
                        assert(mask==int(1+bit(3+g.slope)+bit(6+mod(2*g.slope))));
                    }
                }
                if(common){
                    if(d)assert(L.size()==1&&g.energy==24&&g.d1==-1);
                    else if(r)assert(L.size()==1&&g.energy==36&&g.r1==-1&&g.d1==mod(-m/3));
                    else {
                        assert(L.size()==2);
                        assert((g.energy==0&&g.d1==0&&g.r1==0)||
                               (g.energy==72&&g.d1==mod(m/3)&&g.r1==-1));
                    }
                }
            }
        }
    }
};

// A skew ternary vector has 18 free entries. Split them in thirds.
// mat[k][c][j] is the product of the kth chunk with S_j=z^j+z^-j.
// Slot zero stores the sum constraint instead of the cyclic coefficient.
static W vecs[3][729],mat[3][729][19],squarePart[3][729],pairPart[729][729];
static W crossPart[3][729][19];
static W pairTerm(int k,int c,int l,int v){
    W r=squarePart[l][v];
    for(int i=1+6*k;i<=6+6*k;i++){
        int d=c%3;c/=3;
        r=plus3(r,times3(d,crossPart[l][v][i]));
    }
    return r;
}
static void setup(){
    for(int k=0;k<3;k++)for(int v=0;v<729;v++){
        int q=v;
        W x=0,s=0;
        for(int i=1+6*k;i<=6+6*k;i++){x|=digit(i,q%3);q/=3;}
        vecs[k][v]=x;
        for(int j=1;j<=18;j++){
            W a=0,b=0;
            for(int i=0;i<=18;i++){
                int l=anti(x,i-j),r=anti(x,i+j);
                if(i)a|=digit(i,2*(l+r));
                b|=digit(i,2*(l-r));
            }
            mat[k][v][j]=a;
            crossPart[k][v][j]=b;
            s=plus3(s,times3(at(x,j),neg(b)));
        }
        squarePart[k][v]=s;
    }
    for(int a=0;a<729;a++)for(int b=0;b<729;b++)
        pairPart[a][b]=plus3(squarePart[0][a],pairTerm(0,a,1,b));
}
struct Digits{
    W d,r;
    int a,b,c;
    W column(int j)const {
        return j ? plus3(plus3(mat[0][a][j],mat[1][b][j]),mat[2][c][j])|digit(0,2)
                 : neg(d)|digit(0);
    }
};
struct Axis {
    int a,b,energy,r,d1,need;
};
struct Table {
    W piv[19]{}, pre[19]{};
    W ker[18]{};
    int n=0;
    bool eliminate(W &w,W &y)const{
        while(w){
            int i=low(nz(w));
            if(!piv[i])return false;
            if(at(w,i)==1){w=plus3(w,neg(piv[i]));y=plus3(y,neg(pre[i]));}
            else {w=plus3(w,piv[i]);y=plus3(y,pre[i]);}
        }
        return true;
    }
    void add(W w,W y){
        if(eliminate(w,y)){ker[n++]=y;return;}
        int i=low(nz(w));
        if(at(w,i)==2){w=neg(w);y=neg(y);}
        piv[i]=w;pre[i]=y;
    }
};

struct Case {
    int id;
    Triple u[2][37]{};
    M special=0;
    int n=0,sites[2]{};
    W P=0,Q=0,residues=0;
    int energyU=0;
    Menu menus[2][19];
    vector<Axis> axes[3];
    vector<pair<int,int>> rowSums;
    int half[2]{};
    uint64_t counts[9]{};
    void make(int h,int k,vector<array<int,5>> marks){
        u[0][0]={0,h,-h};u[1][0]={0,k,-k};
        for(auto a:marks){
            int s=a[0],j=a[1];
            assert(0<j&&j<=18&&s>=0&&s<2);
            assert(norm3(u[s][j])==0);
            u[s][j]={a[2],a[3],a[4]};
            u[s][37-j]={-a[2],-a[4],-a[3]};
            special|=bit(j);
        }
        for(int t=0;t<2;t++){
            Row x{},y{};
            for(int j=0;j<37;j++){
                Triple v=u[t][j];
                assert(sum3(v)==0);
                energyU+=norm3(v);
                half[t]+=v[1];
                x[j]=mod(2*delta(v));y[j]=mod(-2*v[0]);
            }
            auto p=conv(x,x),q=conv(x,y);
            for(int j=0;j<=18;j++){P=plus3(P,digit(j,p[j]));Q=plus3(Q,digit(j,2*q[j]));}
        }
        assert(!at(Q,0));
        for(int i=-9;i<=9;i++)for(int j=-9;j<=9;j++){
            int a=half[0],b=half[1];
            if((i+a)%2&&(j+b)%2&&sq(1-2*i)+sq(1-2*j)+2*(sq(i)+sq(j)+sq(a)+sq(b))==446)
                rowSums.push_back({i,j});
        }
        assert(rowSums.size()==1||rowSums.size()==2);
        for(int i=-1;i<=2;i++)for(int j=-1;j<=2;j++){
            if(!permit(i,h)||!permit(j,k))continue;
            int e=energyU+sq(1-3*i)+sq(1-3*j),r=mod(-i-j);
            M m=0;for(auto p:rowSums)m|=bit(mod(p.first-p.second));
            axes[r].push_back({i,j,(668-e)/2,r,mod(i-j),int(m)});
            assert(e%2==0);
        }
        for(int j=1;j<=18;j++){
            if(special&bit(j)){assert(n<2);sites[n++]=j;}
            residues|=digit(j,chi(j));
            for(int k=0;k<2;k++){
                int w=mod(k? -chi(j):chi(j));
                menus[k][j].make(w==1?3:-3,u[0][j],u[1][j],!(special&bit(j)));
            }
        }
        assert(n&&n<=2);
    }
    const Group* menu[19]{};
    int orientation=0;
    Axis central{};
    Digits digitSet{};
    W R=0,cols[19]{};
    Triple E[2][37]{};
    void integer_test(){
        counts[6]++;
        int X[2][111]{},row[2][3]{};
        for(int t=0;t<2;t++){
            int i=t?central.b:central.a;
            E[t][0]={1-2*i,i,i};
            for(int j=1;j<=18;j++)E[t][37-j]={E[t][j][0],E[t][j][2],E[t][j][1]};
            for(int j=0;j<111;j++){
                int v=E[t][j%37][j%3]+u[t][j%37][j%3];
                assert(abs(v)<=3&&v%2);
                X[t][j]=v;row[t][j%3]+=v;
            }
        }
        if(find(rowSums.begin(),rowSums.end(),make_pair((1-row[0][0])/2,(1-row[1][0])/2))==rowSums.end())return;
        counts[7]++;
        for(int d=0;d<=55;d++){
            int s=0;
            for(int t=0;t<2;t++)for(int j=0;j<111;j++)s+=X[t][j]*X[t][(j+d)%111];
            if(s!=(d==0?662:-6))return;
        }
        counts[8]++;
        cout<<"witness "<<id;
        for(auto &v:X)for(int q:v)cout<<" "<<q;
        cout<<endl;
    }
    void rebuild(int j,W x,W y){
        if(j>18){integer_test();return;}
        for(auto &p:menu[j]->letters[at(x,j)][at(y,j)]){
            E[0][j]=p.a;E[1][j]=p.b;
            rebuild(j+1,x,y);
        }
    }
    void assignment(W x){
        W y=Q;
        for(M m=nz(x);m;m&=m-1){
            int i=low(m);
            y=plus3(y,times3(at(x,i),cols[i]));
        }
        bool found=false;
        for(auto &p:rowSums)if(mod(p.first-p.second)==at(y,0))found=true;
        assert(found);
        for(int j=1;j<=18;j++)assert(menu[j]->letters[at(x,j)][at(y,j)].size());
        counts[5]++;
        rebuild(1,x,y);
    }
    void affine(const Table &a,int k,W x){
        if(k==0){assignment(x);return;}
        for(int t=0;t<3;t++){affine(a,k-1,x);x=plus3(x,a.ker[k-1]);}
    }
    void linear(M freeX,M ignore,W fixedX,W fixedY){
        counts[4]++;
        W mask=twice(all^ignore),target=plus3(fixedY,neg(Q));
        // Solve 2(D_0 D_1 + Q') = R_1 on the constrained coordinates.
        for(M m=nz(fixedX);m;m&=m-1){
            int i=low(m);
            target=plus3(target,neg(times3(at(fixedX,i),cols[i])));
        }
        Table A;
        for(M m=freeX;m;m&=m-1){
            int i=low(m);
            A.add(plus3(cols[i],digit(i,-menu[i]->slope))&mask,digit(i));
        }
        for(M m=central.need;m;m&=m-1){
            int q=low(m);
            W rhs=plus3(target,digit(0,q))&mask,Y=0;
            // The accumulator subtracts the pivot preimages from zero.
            if(A.eliminate(rhs,Y))affine(A,A.n,fixedX|neg(Y));
        }
    }
    void finish(M empty,int nBig,M freeX,M ignore,W fixedX,W fixedY){
        if(!nBig){
            linear(freeX,ignore,fixedX,fixedY);
            return;
        }
        while(size_of(empty)>=nBig){
            int j=low(empty);empty&=empty-1;
            auto &L=menus[orientation][j].options[0][0];
            menu[j]=&L[1];
            finish(empty,nBig-1,freeX,ignore|bit(j),fixedX|digit(j,L[1].d1),fixedY);
            menu[j]=&L[0];
        }
    }
    void pick(int q,int energy,M empty,M freeX,M ignore,W fixedX,W fixedY){
        if(q==n){
            if(energy>=0&&energy%72==0&&energy/72<=size_of(empty)){
                counts[3]++;
                finish(empty,energy/72,freeX,ignore,fixedX,fixedY);
            }
            return;
        }
        int j=sites[q];
        for(auto &g:menus[orientation][j].options[at(digitSet.d,j)][at(R,j)]){
            if(energy<g.energy)continue;
            menu[j]=&g;
            pick(q+1,energy-g.energy,empty,freeX|(g.d1<0?bit(j):0),ignore|(g.r1<0?bit(j):0),
                fixedX|(g.d1<0?0:digit(j,g.d1)),fixedY|(g.r1<0?0:digit(j,g.r1)));
        }
    }
    void examine(Digits d){
        counts[0]++;
        W r=plus3(d.r,P);
        M freeX=nz(d.d)&~special,reg=off^special;
        M ignore=reg & nz(r) & ~freeX;
        int need=24*size_of(freeX)+36*size_of(ignore);
        if(need+9*n>330)return;
        counts[1]++;
        auto &allowed=axes[at(r,0)];
        M empty=reg&~(freeX|ignore);
        bool built=false;
        for(auto &a:allowed){
            int remain=a.energy-need;
            if(remain<9*n)continue;
            if(!built){
                counts[2]++;
                for(int j=0;j<19;j++)cols[j]=d.column(j);
                digitSet=d;R=r;built=true;
            }
            central=a;
            for(orientation=0;orientation<2;orientation++){
                for(M m=reg;m;m&=m-1){
                    int j=low(m);
                    menu[j]=&menus[orientation][j].options[at(d.d,j)][at(r,j)][0];
                }
                W fx=digit(0,a.d1) | ((orientation?residues:neg(residues))&twice(ignore));
                pick(0,remain,empty,freeX,ignore,fx,0);
            }
        }
    }
};

int main(int argc,char **argv){
    assert(argc==3);
    int start=atoi(argv[1]),stop=atoi(argv[2]);assert(0<=start&&start<stop&&stop<=729);
    int n;cin>>n;assert(cin&&n>0&&n<=64);
    vector<Case> data(n);
    for(auto &c:data){
        int h,k,m;
        cin>>c.id>>h>>k>>m;assert(cin&&m>0&&m<=2);
        vector<array<int,5>> marks(m);
        for(auto &a:marks){
            for(int &x:a)cin>>x;
            assert(cin && (abs(a[2])+abs(a[3])+abs(a[4])==2));
        }
        c.make(h,k,marks);
    }
    setup();
    for(int c=start;c<stop;c++){
        W p[729],q[729];
        for(int j=0;j<729;j++){
            p[j]=pairTerm(0,j,2,c);
            q[j]=plus3(pairTerm(1,j,2,c),neg(squarePart[2][c]));
        }
        for(int a=0;a<729;a++)for(int b=0;b<729;b++){
            Digits d{vecs[0][a]|vecs[1][b]|vecs[2][c],
                plus3(pairPart[a][b],plus3(p[a],q[b])),a,b,c};
            for(auto& v:data)v.examine(d);
        }
        for(auto &v:data){
            cout<<c<<" "<<v.id;
            for(auto &h:v.counts){cout<<" "<<h;h=0;}
            cout<<"\n";
        }
        cout<<flush;
    }
}
