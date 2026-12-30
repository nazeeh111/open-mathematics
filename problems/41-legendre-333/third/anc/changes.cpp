// How far must the two sign words be from invariance under multiplication
// by ten? The input consists only of the two length-111 projections.
// A ternary vector is represented by two disjoint bit sets, for +1 and -1.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct V {
    U a=0,b=0;
    inline V operator-()const{return {b,a};}
    inline V operator+(V v)const{
        U x=~(a|b),y=~(v.a|v.b);
        return {(x&v.a)|(a&y)|(b&v.b),(x&v.b)|(b&y)|(a&v.a)};
    }
    inline V operator-(V v)const{return *this+(-v);}
    inline int operator[](int k)const{return int(a>>k&1)-int(b>>k&1);}
    inline void set(int k,int t){
        int d=(t%3+3)%3;
        if(d==1)a|=U(1)<<k;
        if(d==2)b|=U(1)<<k;
    }
    inline U mask()const{return a|b;}
};
inline int low(U v){return __builtin_ctzll(v);}
inline int pop(U v){return __builtin_popcountll(v);}
int center(int t){return (t+1)%3-1;}
int mod(int t){return (t%3+3)%3;}
constexpr int N=40,R=18;
struct Term{
    int i,j,weight,carry;
};
struct Site{
    int index=0,direction=0,place=0;
};
struct Basis {
    V pivot[R],expr[R],kernel[N];
    int at[N]{},dim=0,rank=0;
    void insert(V v,int k){
        V u;u.set(k,1);
        while(v.mask()){
            int j=low(v.mask());
            if(!pivot[j].mask()){
                if(v[j]<0){v=-v;u=-u;}
                pivot[j]=v;expr[j]=u;rank++;
                return;
            }
            if(v[j]>0){v=v-pivot[j];u=u-expr[j];}
            else {v=v+pivot[j];u=u+expr[j];}
        }
        at[dim]=k;kernel[dim++]=u;
    }
    V solve(V t){
        V x;
        while(t.mask()){
            int i=low(t.mask());
            assert(pivot[i].mask());
            if(t[i]>0){t=t-pivot[i];x=x+expr[i];}
            else{t=t+pivot[i];x=x-expr[i];}
        }
        return x;
    }
};
struct Conditions{
    V a[48]{};
    int rank=0;
    bool add(V r,int m){
        while(r.mask()){
            int j=low(r.mask());
            if(!a[j].mask()){
                a[j]=r[j]>0?r:-r;
                return ++rank<m+4; // includes the column equal to one
            }
            r=r[j]>0?r-a[j]:r+a[j];
        }
        return true;
    }
};
struct Search {
    int m=0,n=0,bound;
    int P[2][111]{};
    Site site[222]{};
    vector<Term> terms[R+1];
    V L[N],D[N],normal[R+1];
    int lag[R+1]{1,2,3,4,5,6,7,8,9,13,14,15,16,17,18,25,26,27,37};
    U skew,total;
    long long words=0,systems=0,kept=0,trials=0,passed=0;
    long long dist[128]{},weights[48][48]{};
    V current,bias;
    int tval[N]{},centerCost;
    long long classes[9]{};
    int code;
    int depth[3][222]{};
    int var(int i)const{return site[i].index;}
    int dir(int i)const{return site[i].direction;}
    int cost(U x)const{return pop(x)+pop(x&skew);}
    void build(){
        // Noncentral mixed triples. The first word gets one variable
        // per pair of opposite three-cycles, the second gets one per cycle.
        for(int u=0;u<2;u++){
            string x;cin>>x;assert(x.size()==111);
            for(int i=0;i<111;i++){
                P[u][i]=2*(x[i]-'0')-3;
                assert(x[i]==x[10*i%111]);
            }
            for(int i=1;i<111;i++)if(i%37&&abs(P[u][i])==1&&!dir(111*u+i)){
                for(int t=0,j=i;t<3;t++,j=10*j%111){
                    site[111*u+j]={m,1,t};tval[m]=center(j);
                    if(!u)site[111-j]={m,-1,t};
                }
                m++;
            }
            if(!u)n=m;
        }
        assert((m==39&&n==15)||(m==40&&n==14));
        total=(U(1)<<m)-1;skew=(U(1)<<n)-1;
        // Columns m,m+1 are central depths at t=1 and t=0 in A.
        // Columns m+2,m+3 encode the sign of the noncentral variation and 1.
        site[37]={m,1,0};site[74]={m,-1,0};site[0]={m+1,1,0};
        for(int l=0;l<=R;l++){
            int h=lag[l];
            int z[48]{},d[48]{};
            for(int u=0;u<2;u++)for(int i=0;i<111;i++){
                int j=(i+h)%111,a=P[u][i]*P[u][j];
                if(abs(a)!=1)continue;
                int c=(center(i)+center(h)-center(j))/3;
                int x=u*111+i,y=u*111+j;
                terms[l].push_back({x,y,a,c});
                z[var(x)]-=a*dir(x);z[var(y)]+=a*dir(y);
                z[m+3]-=a*c;
                d[var(x)]-=a*dir(x)*site[x].place;
                d[var(y)]+=a*dir(y)*site[y].place;
            }
            for(int j=0;j<m+4;j++)normal[l].set(j,z[j]);
            if(l<R)for(int j=0;j<m;j++){L[j].set(l,z[j]);D[j].set(l,d[j]);}
            else for(int j=0;j<m;j++)assert(mod(z[j])==0&&mod(d[j])==0);
        }
    }

    // Complete a consistent row echelon system. Only the first m+1
    // coordinates are free. The final three prescribe (central sign,
    // global direction sign,1).
    void solve(const Conditions& A,int j,V x,V p){
        if(j<0){
            trials++;
            for(int l=0;l<=R;l++)for(int r=0;r<(l==R?1:3);r++){
                int linear=0,square=0,mass=0;
                for(auto t:terms[l]){
                    int a=t.i,b=t.j;
                    int val=x[var(b)]*dir(b)-x[var(a)]*dir(a)-t.carry
                        +x[m+2]*(depth[r][b]-depth[r][a]);
                    linear+=t.weight*val;
                    square+=t.weight*val*val;mass+=t.weight;
                }
                assert(linear%3==0&&mass%3==0);
                if((square-2*(mass/3))%3)return;
            }
            passed++;
            cout<<"candidate ";
            for(int h=0;h<m;h++)cout<<mod(current[h]);cout<<" ";
            for(int h=0;h<m;h++)cout<<mod(p[h]);cout<<" ";
            for(int h=0;h<m+4;h++)cout<<mod(x[h]);cout<<endl;
            return;
        }
        V y=A.a[j];
        if(y.mask()){
            int z=pop(y.a&x.b)+pop(y.b&x.a)-pop(y.a&x.a)-pop(y.b&x.b);
            x.set(j,z);
            solve(A,j-1,x,p);
        }else for(int e=-1;e<=1;e++){V w=x;w.set(j,e);solve(A,j-1,w,p);}
    }
    void check(V p,int distance){
        systems++;dist[distance]++;classes[code]++;
        for(int i=0;i<222;i++){
            Site u=site[i];if(!u.direction||u.index>=m)continue;
            int j=u.index;
            for(int k=0;k<3;k++){
                int r=(k+u.place)%3;
                depth[k][i]=u.direction*(r*p[j]+(r==2)*current[j]);
            }
        }
        Conditions A;
        for(int l=0;l<=R;l++){
            int v=0;
            for(auto t:terms[l])v+=t.weight*(depth[0][t.j]-depth[0][t.i]);
            V row=normal[l];row.set(m+2,v);
            if(!A.add(row,m))return;
        }
        for(int l=0;l<R;l++)for(int r=1;r<3;r++){
            int a[48]{};
            for(auto t:terms[l]){
                int i=t.i,j=t.j;
                int u=depth[0][j]-depth[0][i],v=depth[r][j]-depth[r][i];
                int z=t.weight*(v-u);
                a[var(j)]+=2*z*dir(j);
                a[var(i)]-=2*z*dir(i);
                a[m+2]+=z*(v+u);
                a[m+3]-=2*z*t.carry;
            }
            V row;
            for(int j=0;j<m+4;j++)row.set(j,a[j]);
            if(!A.add(row,m))return;
        }
        kept++;
        for(int g:{1,-1})for(int t:{1,-1}){
            V x;x.set(m+1,t);x.set(m+2,g);x.set(m+3,1);
            bool valid=true;
            for(int h=m+1;h<m+4;h++){
                V y=A.a[h];
                if((pop(y.a&x.b)+pop(y.b&x.a)-pop(y.a&x.a)-pop(y.b&x.b))%3)valid=false;
            }
            if(valid)solve(A,m,x,p);
        }
    }

    Basis slopes;
    int charge[N];
    U pay;
    void recurse(int first,V p,int room){
        if(cost(p.mask()&pay)<=room)check(p+bias,centerCost+2*cost(current.mask())+3*cost(p.mask()&~current.mask()));
        for(int j=first;j<slopes.dim;j++)if(charge[j]<=room){
            V y=slopes.kernel[j];
            recurse(j+1,p+y,room-charge[j]);
            recurse(j+1,p-y,room-charge[j]);
        }
    }
    void signature(V s,int w){
        words++;
        weights[pop(s.mask()&skew)][pop(s.mask()&~skew)]++;
        current=s;
        int anchor=low(s.mask());
        V rhs;
        slopes=Basis{};
        for(U b=s.mask();b;b&=b-1){
            int j=low(b);
            if(j!=anchor)slopes.insert(L[j],j);
            rhs=s[j]==1?rhs-D[j]:rhs+D[j];
        }
        for(int j=m-1;j>=0;j--)if(!s[j])slopes.insert(L[j],j);
        assert(slopes.rank==R&&slopes.dim==m-1-R);
        pay=total^s.mask();
        for(int i=0;i<slopes.dim;i++){
            int k=slopes.at[i];
            charge[i]=s[k]?0:1+(k<n);
            pay&=~(U(1)<<k);
        }
        // The row multiplier adds rho*t to each depth. Only B also
        // allows an independent translation of its depth by beta.
        // On the support of s every comparison changes two depths.
        for(int rho=0;rho<3;rho++)for(int beta=0;beta<3;beta++){
            centerCost=2*(rho!=0)+(mod(rho+beta)!=0)+(mod(beta-rho)!=0);
            if(2*w+centerCost>bound)continue;
            code=3*rho+beta;bias=V{};
            V y=rhs;
            for(int j=0;j<m;j++)if(!s[j]){
                bias.set(j,rho*tval[j]+(j>=n?beta:0));
                if(bias[j])y=bias[j]==1?y-L[j]:y+L[j];
            }
            recurse(0,slopes.solve(y),(bound-2*w-centerCost)/3);
        }
    }
    vector<V> list(Basis&b,int first,int end){
        vector<V> v(1);
        for(int i=first;i<end;i++){
            int n=v.size();v.resize(3*n);
            for(int j=0;j<n;j++){v[n+j]=v[j]+b.kernel[i];v[2*n+j]=v[j]-b.kernel[i];}
        }
        return v;
    }
    void run(int lo,int hi){
        Basis b;
        for(int i=0;i<m;i++)b.insert(L[i],i);
        assert(b.rank==R&&b.dim==m-R);
        auto x=list(b,0,11),y=list(b,11,b.dim);
        assert(0<=lo&&lo<=hi&&hi<=int(y.size()));
        for(int k=lo;k<hi;k++)for(auto u:x){
            V v=u+y[k];U mask=v.mask();
            int w=cost(mask);
            if(w>bound/2||!mask||v[low(mask)]!=1)continue;
            signature(v,w);
        }
        for(int i=0;i<=n;i++)for(int j=0;j<=m-n;j++)if(weights[i][j])
            cout<<"weight "<<i<<" "<<j<<" "<<weights[i][j]<<"\n";
        for(int j=0;j<=bound;j++)if(dist[j])cout<<"score "<<j<<" "<<dist[j]<<"\n";
        cout<<"actions";for(auto z:classes)cout<<" "<<z;cout<<"\n";
        cout<<"total "<<lo<<" "<<hi<<" "<<words<<" "<<systems<<" "<<kept<<" "<<trials<<" "<<passed<<endl;
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);assert(argc==4);
    clock_t t=clock();
    Search s;s.bound=atoi(argv[3]);assert(s.bound>=0&&s.bound<128);
    s.build();s.run(atoi(argv[1]),atoi(argv[2]));
    cerr<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
}
