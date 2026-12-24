// Independent sign recovery from moment equations of the individual rows.
// Use raw, translated moments and combine by the binomial theorem.
#include <algorithm>
#include <array>
#include <bitset>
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
using Col=array<int,8>;
using Word=array<int,18>;
using Moment=array<int,5>;
using Bits=bitset<333>;
constexpr int weight[6]={1,1,5,11,11,13};
static int mod(int v){return (v%37+37)%37;}
static int inv[37],bin[5][5];
static void require(bool t){if(!t){cerr<<"failed consistency test"<<endl;exit(2);}}
static U dilate(U a,int u){
    U b=0;
    for(int j=0;j<37;j++)if(a>>j&1)b|=U(1)<<mod(j*u);
    return b;
}
static Moment moments(U support){
    Moment r{};
    for(int j=36;j>=0;j--){
        int y=(support>>j&1)?-1:1;
        for(int n=0;n<=4;n++){r[n]+=y;y=mod(y*j);}
    }
    for(int& t:r)t=mod(t);
    return r;
}
struct Bucket{
    vector<Duo> names;
    int first[37*37*37]{};
    vector<int> tail;
    void put(U a,U b,int k){
        tail.push_back(first[k]);names.push_back({a,b});first[k]=int(tail.size());
    }
};
static Bucket archive[3][37];
static void prepare(istream& in){
    for(int a=1;a<37;a++)for(int b=1;b<37;b++)if(mod(a*b)==1)inv[a]=b;
    for(int m=0;m<=4;m++)for(int j=0;j<=m;j++)
        bin[m][j]=!j||m==j?1:bin[m-1][j]+bin[m-1][j-1];
    for(int k=0;k<3;k++){
        int t,m;string label;
        require(bool(in>>label>>t>>m)&&t==k&&label=="catalogue");
        set<Duo> records;
        for(int n=0;n<m;n++){
            U x,y;require(bool(in>>x>>y));
            for(int d=0,u=1;d<18;d++,u=mod(u*5))
                for(int a:{u,37-u})for(int b:{u,37-u}){
                    U v=dilate(x,a),w=dilate(y,b);
                    records.insert({v,w});
                    if(!t)records.insert({w,v});
                }
        }
        for(auto [x,y]:records){
            auto a=moments(x),b=moments(y);
            require(a[0]==weight[2*k]&&b[0]==weight[2*k+1]&&a[1]==0&&b[1]==0);
            int s=mod(a[0]*a[2]);
            require(mod(s+b[0]*b[2])==0);
            require(!mod(a[0]*a[4]+b[0]*b[4]+3*(a[2]*a[2]+b[2]*b[2])));
            int key=a[4]*1369+b[3]*37+a[3];
            archive[t][s].put(x,y,key);
        }
    }
}
struct Total{
    U cases,bad,num[5],possible,terminal,signs;
};
static Total total;
static Word profile[6],w,role,center,reflect;
static vector<int> positions[6];
static Bucket* stores[3];
static int s2[3],M,dim;
static void check_bits(const U* data){
    Bits bits[2];
    for(int z=0;z<333;z++){
        for(int side=0;side<2;side++){
            int i=9*side+z%9;
            bool y=(data[role[i]]>>mod(reflect[i]*(z%37-center[i]))&1)!=0;
            bits[side][z]=y^(w[i]<0);
        }
    }
    total.signs++;
    require(bits[0].count()==166&&bits[1].count()==166);
    for(int h=166;h>=1;h--){
        int c=0;
        for(const Bits& b:bits)c+=int((b&((b<<h)|(b>>(333-h)))).count());
        if(c!=165)return;
    }
    cout<<"solution\n";
    for(const Bits& b:bits){
        for(int j=0;j<333;j++)cout<<(b[j]?'-':'+');
        cout<<endl;
    }
    exit(9);
}
static void expand(int r,const int* idx,U* data){
    if(!r){check_bits(data);return;}
    auto& b=*stores[r-1];
    for(int i=idx[r-1];i>0;i=b.tail[i-1]){
        data[2*r-2]=b.names[i-1][0];
        data[2*r-1]=b.names[i-1][1];
        expand(r-1,idx,data);
    }
}
static int signs[6];
static void direct(const int* idx){
    total.terminal++;
    for(int g=0;g<dim;g++){
        int mask=signs[g];
        for(int i:positions[g]){
            reflect[i]=1-2*(mask&1);mask>>=1;
        }
    }
    U data[6]{};
    expand(M,idx,data);
}
static inline int shifted(int i,int d){return (i/9)*9+(i+d)%9;}
// Without the variable third moments and first fourth moments, compute
// the translated moments at the literal indices.
static Col initial(){
    Moment raw[18]{};
    for(int i=0;i<18;i++){
        int h=role[i],g=h/2;
        int a=weight[g*2],b=weight[g*2+1];
        int u=mod(s2[g]*inv[a]),v=mod(-s2[g]*inv[b]);
        Moment base{weight[h],0,h%2?v:u,0,h%2?mod(-3*(u*u+v*v)*inv[b]):0};
        for(int j=0;j<=4;j++){
            int val=0;
            for(int k=0;k<=j;k++)val=mod(val*center[i]+bin[j][k]*base[k]);
            raw[i][j]=w[i]>0?val:-val;
        }
    }
    Col out{};
    for(int d=1;d<=4;d++)for(int p=1;p<=4;p++){
        int a=0;
        for(int i=0;i<18;i++){
            int j=shifted(i,d);
            for(int k=0;k<=p;k++)a+=(k%2?-1:1)*bin[p][k]*raw[i][k]*raw[j][p-k];
        }
        if(p<3)require(!mod(a));
        else out[(p==4?0:4)+d-1]=mod(-a);
    }
    return out;
}
struct Option{Col coeff;int orient;};
static vector<Option> options[6];
static Col target,unit[18],fours[3];
static int chosen[6];
static void eliminate_fourths(){
    target=initial();
    fill(fours,fours+3,Col{});
    for(int r=0;r<18;r++){
        int h=role[r],g=h/2,z=(w[r]>0?1:-1);
        int mul=(h%2?mod(-weight[2*g]*inv[weight[2*g+1]]):1);
        for(int d=1;d<=4;d++){
            int i=shifted(r,9-d),j=shifted(r,d);
            unit[r][d+3]=mod(z*(w[i]-w[j]));
            unit[r][d-1]=mod(4*z*((center[r]-center[i])*w[i]-(center[j]-center[r])*w[j]));
            fours[g][d-1]=mod(fours[g][d-1]+mul*z*(w[i]+w[j]));
        }
    }
    vector<Col*> all{&target};
    for(auto& v:unit)all.push_back(&v);
    for(int j=0;j<M;j++)all.push_back(&fours[j]);
    for(int j=0;j<M;j++){
        int k=j;
        while(k<4&&!fours[j][k])k++;
        require(k<4);
        for(auto v:all)swap((*v)[k],(*v)[j]);
        int z=inv[fours[j][j]];
        for(auto v:all)(*v)[j]=mod((*v)[j]*z);
        for(int t=0;t<4;t++)if(t!=j&&fours[j][t]){
            int s=fours[j][t];
            for(auto v:all)(*v)[t]=mod((*v)[t]-s*(*v)[j]);
        }
    }
    for(int i=0;i<dim;i++){
        auto& p=positions[i];
        options[i].clear();
        require(!p.empty());
        int n=int(p.size());
        for(int mask=0;mask<1<<(n-1);mask++){
            int bits=mask<<1;
            Col coeff{};
            for(int j=0;j<n;j++){
                int z=bits>>j&1?-1:1;
                for(int l=0;l<8;l++)coeff[l]+=z*unit[p[j]][l];
            }
            for(int& v:coeff)v=mod(v);
            options[i].push_back({coeff,bits});
        }
    }
}
using Solution=array<int,9>;
static void enumerate(const Solution& offset,const Solution* delta,int n){
    if(n>1){
        auto v=offset;
        for(int j=0;j<37;j++){
            enumerate(v,delta,n-1);
            for(int i=0;i<M*3;i++)v[i]=mod(v[i]+delta[n-1][i]);
        }
        return;
    }
    // Pack the three moment indices of each pair into separate base-37 digits.
    int ord[3]={0,1,2};
    if(n){
        int best=0;
        for(int j=0;j<M;j++)
            if(delta[0][2*j]||delta[0][2*j+1]||delta[0][dim+j])best=j;
        swap(ord[0],ord[best]);
    }
    int limit=n?37:1;
    int j=ord[0],a=offset[2*j],b=offset[2*j+1],c=offset[dim+j];
    int x=n?delta[0][2*j]:0,y=n?delta[0][2*j+1]:0,z=n?delta[0][dim+j]:0;
    int index[3];
    const auto& h=*stores[j];
    for(int r=0;r<limit;r++){
        if((index[j]=h.first[(c*37+b)*37+a])){
            int u=1;
            for(;u<M;u++){
                int v=ord[u];
                auto at=[&](int q){return r?mod(offset[q]+r*delta[0][q]):offset[q];};
                int l=at(2*v)+37*at(2*v+1)+1369*at(dim+v);
                if(!(index[v]=stores[v]->first[l]))break;
            }
            if(u==M)direct(index);
        }
        a+=x;if(a>=37)a-=37;
        b+=y;if(b>=37)b-=37;
        c+=z;if(c>=37)c-=37;
    }
}
template<int P>static void solve(){
    constexpr int K=P*2,L=8-P;
    using Row=array<int,K+1>;
    Row mat[L];
    int piv[K],freecol[K];
    total.cases++;
    for(int j=0;j<L;j++)mat[j][K]=target[P+j];
    for(int i=0;i<K;i++){
        const Col& col=options[i][chosen[i]].coeff;
        for(int j=0;j<L;j++)mat[j][i]=col[P+j];
    }
    int rank=0,nf=0;
    for(int i=0;i<K;i++){
        int h=rank;
        while(h<L&&!mat[h][i])h++;
        if(h==L){freecol[nf++]=i;continue;}
        if(h!=rank)swap(mat[h],mat[rank]);
        int v=inv[mat[rank][i]];
        for(int j=i+1;j<=K;j++)mat[rank][j]=(mat[rank][j]*v)%37;
        for(int j=rank+1;j<L;j++)if(int r=mat[j][i]){
            for(int k=i+1;k<=K;k++)
                mat[j][k]=(mat[j][k]+(37-r)*mat[rank][k])%37;
        }
        piv[rank++]=i;
    }
    for(int j=rank;j<L;j++)if(mat[j][K]){total.bad++;return;}
    require(nf<=4);
    total.num[nf]++;
    U how=1;
    for(int j=0;j<nf;j++)how*=37;
    total.possible+=how;
    Solution rows[5]{};
    for(int entry=0;entry<=nf;entry++){
        auto& v=rows[entry];
        if(entry)v[freecol[entry-1]]=1;
        for(int r=rank;r>0;){
            --r;
            int l=piv[r],s=entry?0:mat[r][K];
            for(int j=l+1;j<K;j++)s-=mat[r][j]*v[j];
            v[l]=mod(s);
        }
        for(int l=0;l<P;l++){
            int s=entry?0:target[l];
            for(int j=0;j<K;j++)s-=options[j][chosen[j]].coeff[l]*v[j];
            v[K+l]=mod(s);
        }
    }
    enumerate(rows[0],rows+1,nf);
}
static void run(istream& in){
    int w0;string letters;
    require(bool(in>>w0>>letters)&&w0>=0&&w0<6&&letters.size()==18);
    w=profile[w0];M=2+(w0>=4);dim=2*M;
    for(auto& p:positions)p.clear();
    for(int i=0;i<18;i++){
        role[i]=letters[i]-'0';
        require(role[i]>=0&&role[i]<dim&&weight[role[i]]==abs(w[i]));
        positions[role[i]].push_back(i);
        require(bool(in>>center[i])&&0<=center[i]&&center[i]<37);
    }
    for(int i=0;i<M;i++){
        require(bool(in>>s2[i])&&s2[i]>=0&&s2[i]<37);
        stores[i]=&archive[i][s2[i]];
    }
    eliminate_fourths();
    for(int j=0;j<dim;j++)chosen[j]=signs[j]=0;
    while(true){
        if(M==3)solve<3>();else solve<2>();
        int j=dim;
        while(j--){
            if(++chosen[j]<int(options[j].size())){
                signs[j]=options[j][chosen[j]].orient;
                break;
            }
            chosen[j]=signs[j]=0;
        }
        if(j<0)break;
    }
}
int main(int argc,char**argv){
    require(argc==3);
    ifstream pro(argv[1]),db(argv[2]);
    for(auto& w:profile)for(int& s:w)require(bool(pro>>s));
    prepare(db);
    int lo,hi;
    while(cin>>lo>>hi){
        auto tm=clock();
        require(0<=lo&&lo<hi);
        total=Total{};
        for(int i=lo;i<hi;i++)run(cin);
        cout<<"work "<<lo<<" "<<hi<<" "<<total.cases<<" "<<total.bad;
        for(U n:total.num)cout<<" "<<n;
        cout<<" "<<total.possible<<" "<<total.terminal<<" "<<total.signs<<endl;
        cerr<<lo<<" "<<hi<<" "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
    }
    require(cin.eof());
}
