// Four independent columns in a three-dimensional affine space.
// Enumerate primitive coefficient vectors in residue order. For each
// total, compute the full admissible alphabet before testing counts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#include <ctime>
#include <cstdlib>
using namespace std;
using A=array<int,4>;
using U=uint64_t;
using Key=array<int,6>;
static constexpr int H[7][2]={{0,0},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
static A letters[40];
static int name0(int x,int y){
    int a=abs(x),b=abs(y),c=abs(x-y);
    return 16*min({a,b,c})+max({a,b,c});
}
static int inner(A v,A w){return v[0]*w[0]+v[1]*w[1]+v[2]*w[2]+v[3]*w[3];}
static int mod(A p,int h){
    int t=h;
    for(int x:p)t=gcd(t,x);
    return t;
}
static bool full(U s){
    int n=0;
    A a[4];int pivot[4];
    for(;s;s&=s-1){
        A r=letters[__builtin_ctzll(s)];
        for(int j=0;j<n;j++){
            int x=r[pivot[j]],y=a[j][pivot[j]];
            if(x)for(int k=0;k<4;k++)r[k]=y*r[k]-x*a[j][k];
        }
        for(int k=0;k<4;k++)if(r[k]){
            if(n==3)return true;
            pivot[n]=k;
            a[n++]=r;
            break;
        }
    }
    return false;
}
struct Item{A x,y;int digit;};
static vector<Item> slots;
static int names[256];
static vector<Key> keys;
static vector<U> bits;
static vector<array<int,12>> inp;
static map<Key,vector<int>> bykey;
static void init(){
    for(int i=0;i<40;i++)for(int j=0,p=1;j<4;j++,p*=3)letters[i][j]=i/p%3-1;
    for(int i=0;i<2401;i++){
        A x,y;
        for(int j=3,n=i;j>=0;j--,n/=7){x[j]=H[n%7][0];y[j]=H[n%7][1];}
        slots.push_back({x,y,i});
    }
    map<Key,int> S;
    for(;;){
        Key t;array<int,12> row;
        int a,b;
        if(!(cin>>a))break;
        for(int j=0;j<6;j++){
            if(j)cin>>a;
            cin>>b;
            row[2*j]=a;row[2*j+1]=b;t[j]=name0(a,b);names[t[j]]=1;
        }
        sort(t.begin(),t.end());
        bykey[t].push_back(int(inp.size()));inp.push_back(row);S[t]++;
    }
    int c=0;
    for(int& x:names)if(x)x=++c;
    if(c!=60||S.size()!=5861)abort();
    for(auto [x,n]:S){
        U b=0;
        for(int i:x)b|=U(1)<<names[i];
        keys.push_back(x);bits.push_back(b);
    }
}
using V=array<int,3>;
using Word=array<int,12>;
static Word unpack(int i,int j){
    Word v{};
    for(int r=0;r<2;r++){
        int n=r==0?i:j;
        for(int k=2;k>=0;k--){v[6*r+k*2]=H[n%7][0];v[6*r+2*k+1]=H[n%7][1];n/=7;}
    }
    return v;
}
static V add(V a,V b,int y=1){
    return {a[0]+y*b[0],a[1]+y*b[1],a[2]+y*b[2]};
}
static V mul(V a,int s){return {a[0]*s,a[1]*s,a[2]*s};}
static V cross(V a,V b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
static int dot(V a,V b){
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}
static int m(int x){return x%167;}
static V red(V v){return {m(v[0]),m(v[1]),m(v[2])};}
static V sym[343][343],skew[343][343];
static V prod(const Word& v,const Word& w,bool alt){
    int r[9]{};
    for(int k=0;k<=6;k+=6)for(int i=0;i<6;i++)for(int j=0;j<6;j++){
        int s=i/2+3*(i%2)-j/2-3*(j%2);
        r[(s+9)%9]+=v[k+i]*w[k+j];
    }
    if(alt)return {r[3]-r[6],r[1]-r[7]-r[8]+r[2],r[4]-r[7]-r[5]+r[2]};
    return {r[0]-r[6],r[1]-r[7],r[4]-r[7]};
}
static V norm(const Word& v){return prod(v,v,false);}
static void init2(){
    for(int i=0;i<343;i++)for(int j=0;j<343;j++){
        auto v=unpack(i,0),w=unpack(j,0);
        skew[i][j]=prod(v,w,true);
        for(int k=0;k<6;k++)v[k]-=w[k];
        sym[i][j]=norm(v);
    }
}
static int enc(A a){
    int r=0;
    for(int x:a)r=r*3+x+1;
    return min(r,80-r);
}
struct Block{
    A code;
    V q[6];
    V r[3];
    U mask;
    int ties;
    Block(A v,int eq):code(v),mask(0),ties(0){
        for(int k=1;k<4;k++)if(eq>>(k-1)&1){
            if(v[k-1]>v[k]){ties=-1;return;}
            if(v[k-1]==v[k])ties|=1<<(k-1);
        }
        for(int j=0;j<6;j++){
            A w{};
            for(int k=0;k<4;k++)w[k]=unpack(v[k],0)[j];
            int u=enc(w);
            if(u<40)mask|=U(1)<<u;
        }
        for(int j=0;j<3;j++){
            int k=(j+1)%3;
            q[j]=sym[v[0]][v[j+1]];
            q[j+3]=sym[v[j+1]][v[k+1]];
            r[j]=add(add(skew[v[j+1]][v[k+1]],skew[v[0]][v[j+1]]),skew[v[0]][v[k+1]],-1);
        }
    }
};
static vector<Block> makeblock(const vector<int> *C,int eq){
    vector<Block> B;
    B.reserve(C[0].size()*C[1].size()*C[2].size());
    for(int a:C[0])for(int b:C[1])for(int c:C[2]){
        A z{};
        int x=a,y=b,t=c;
        for(int l=3;l>=0;l--){z[l]=(x%7)*49+(y%7)*7+t%7;x/=7;y/=7;t/=7;}
        Block P(z,eq);
        if(P.ties>=0)B.push_back(P);
    }
    return B;
}
static V hvalue(const V P[],V x,V y){
    V v{};
    for(int j=0;j<3;j++){
        int k=(j+1)%3;
        V z=add(add(P[j],P[k]),P[3+j],-1);
        v=red(add(add(v,P[j],m(2*x[j]*y[j])),z,m(x[j]*y[k]+x[k]*y[j])));
    }
    return v;
}
static bool cubic(const V P[],V c){
    int j=0;while(!c[j])j++;
    V a=hvalue(P,c,c);
    if(a==V{})return false;
    for(int k=0;k<4;k++){
        V t{};t[(j+1)%3]=1;t[(j+2)%3]=k;
        V u=hvalue(P,c,t),v=hvalue(P,t,t);
        if(m(dot(a,cross(u,v))))return true;
    }
    return false;
}
static int inc(int k,V v,V& u){
    if(k==0){
        if(v==V{})return 0;
        u=v;return 1;
    }
    if(k==1){
        V w=red(cross(v,u));
        if(w==V{})return 1;
        u=w;return 2;
    }
    return k==3||m(dot(v,u))?3:2;
}
static U visits[6]{};
// Use exact linear elimination for the remaining column multiplicities.
using I=long long;
static int label(const Word& w){
    int k=0;
    for(int i=0;i<6;i++){
        int j=0;
        while(j<7&&(H[j][0]!=w[2*i]||H[j][1]!=w[2*i+1]))j++;
        if(j>=7)abort();
        k=k*7+j;
    }
    return k;
}
struct Solve{
    int n=0;
    Word M[27];
    I row[16][28]{};
    int piv[16],freepos[27],first[27]{};
    int r=0,k=0;
    I at[27]{};
    void fill(const Word& w){
        if(n>=27)abort();
        M[n]=w;
        for(int i=0;i<12;i++)row[i][n]=w[i];
        V v=norm(w);
        for(int i=0;i<3;i++)row[i+12][n]=v[i];
        row[15][n]=1;n++;
    }
    bool reduce(const array<Word,4>& B,const Word& v){
        int cnt=0;
        for(int j=0;j<n;j++)for(const Word& t:B)if(M[j]==t)first[j]=1,cnt++;
        if(cnt!=4)abort();
        for(int i=0;i<12;i++)row[i][n]=v[i];
        row[12][n]=167;row[15][n]=37;
        for(int j=0;j<n;j++){
            int i=r;while(i<16&&!row[i][j])i++;
            if(i>=16){freepos[k++]=j;continue;}
            if(i!=r)for(int p=0;p<=n;p++)swap(row[i][p],row[r][p]);
            piv[r]=j;
            for(int f=0;f<16;f++)if(f!=r&&row[f][j]){
                I a=row[r][j],b=row[f][j],d=0;
                for(int h=0;h<=n;h++){
                    I z=a*row[f][h]-b*row[r][h];
                    d=gcd(d,z);row[f][h]=z;
                }
                if(d)for(int h=0;h<=n;h++)row[f][h]/=d;
            }
            for(int q=0;q<16;q++)for(int h=0;h<=n;h++)if(abs(row[q][h])>1000000000)abort();
            r++;
        }
        for(int i=r;i<16;i++)if(row[i][n])return false;
        return true;
    }
    bool search(int j,int left){
        if(j==k){
            for(int i=0;i<r;i++){
                I z=row[i][n],d=row[i][piv[i]];
                for(int h=0;h<k;h++)z-=row[i][freepos[h]]*at[freepos[h]];
                if(z%d||z/d<first[piv[i]]||z/d>37)return false;
                at[piv[i]]=z/d;
            }
            return true;
        }
        for(int i=0;i<r;i++){
            I y=row[i][n],d=row[i][piv[i]];
            for(int h=0;h<j;h++)y-=row[i][freepos[h]]*at[freepos[h]];
            I low=min(I(0),d),high=max(I(0),d);
            for(int h=j;h<k;h++){
                I a=row[i][freepos[h]];
                y-=a*first[freepos[h]];
                low=min(low,a);high=max(high,a);
            }
            y-=d*first[piv[i]];
            if(y<low*left||y>high*left)return false;
        }
        int a=freepos[j];
        for(int u=0;u<=left;u++){
            at[a]=first[a]+u;
            if(search(j+1,left-u))return true;
        }
        return false;
    }
    bool possible(const array<Word,4>& B,const Word& v){
        if(!reduce(B,v))return false;
        visits[4]++;
        if(!search(0,33))return false;
        visits[5]++;
        int s=0;
        for(int i=0;i<n;i++)s+=at[i];
        if(s!=37)abort();
        return true;
    }
};
static int indexw;
static Word target;
static int available(const array<Word,4>& W,int g,int rank){
    Solve prob{};
    V R[12];int i=-1,j=-1,k=-1,d=0;
    for(int l=0;l<12;l++){
        for(int b=0;b<3;b++)R[l][b]=W[1+b][l]-W[0][l];
        if(!d&&R[l]!=V{}){
            if(i<0)i=l;
            else if(j<0){if(cross(R[i],R[l])!=V{})j=l;}
            else if((d=dot(R[l],cross(R[i],R[j]))))k=l;
        }
    }
    if(!d)abort();
    V a=cross(R[j],R[k]),b=cross(R[k],R[i]),c=cross(R[i],R[j]);
    int count=0;
    for(int r=-1;r<=1;r++)for(int s=-1;s<=1;s++)for(int t=-1;t<=1;t++){
        V h=add(add(mul(a,r-W[0][i]),b,s-W[0][j]),c,t-W[0][k]);
        if(max({abs(h[0]),abs(h[1]),abs(h[2]),abs(d-h[0]-h[1]-h[2])})>abs(d))continue;
        bool ok=true;Word word{};
        for(int l=0;l<12;l+=2){
            int x=d*W[0][l]+dot(R[l],h),y=d*W[0][l+1]+dot(R[l+1],h);
            word[l]=x/d;word[l+1]=y/d;
            if(x%d||y%d||max({abs(x),abs(y),abs(x-y)})>abs(d)){ok=false;break;}
        }
        if(ok){prob.fill(word);count++;}
    }
    if(count<4)abort();
    if(prob.possible(W,target)){
        cout<<"frame "<<indexw<<" "<<g<<" "<<rank<<" "<<count;
        for(auto v:W)cout<<" "<<label(v);
        for(int j=0;j<count;j++)cout<<" "<<label(prob.M[j])<<" "<<prob.at[j];
        cout<<"\n";
    }
    return count;
}
static void analyze(const Block& A,const Block& B){
    if(A.ties)for(int k=1;k<4;k++)if(A.ties>>(k-1)&1&&B.code[k]<=B.code[k-1])return;
    visits[0]++;
    int g=0,r=0;
    V P[6],p{},q{},u[3];
    for(int j=0;j<3;j++){
        u[j]=add(A.r[j],B.r[j]);
        g=inc(g,u[j],p);
        if(g>=2)break;
    }
    for(int j=0;j<6;j++){
        P[j]=add(A.q[j],B.q[j]);
        r=inc(r,P[j],q);
        if(r>=2&&g>=2)return;
    }
    visits[1]++;
    if(g==1&&r==3){
        V c{u[1][0],u[2][0],u[0][0]};
        for(int j=1;j<3&&c==V{};j++)c={u[1][j],u[2][j],u[0][j]};
        if(c==V{})abort();
        if(cubic(P,c))return;
    }
    visits[2]++;
    if(!full(A.mask|B.mask))return;
    visits[3]++;
    array<Word,4> W;
    for(int i=0;i<4;i++)W[i]=unpack(A.code[i],B.code[i]);
    available(W,g,r);
}
static int piece,which;
static void real_run(A z,int h,int i,const vector<Item>& valid){
    // Split heavy classes across separately resumable total indices.
    int eq=0;
    for(int k=1;k<4;k++)if(z[k]==z[k-1])eq|=1<<(k-1);
    for(int id:bykey.at(keys[i])){
        if(id%piece!=which)continue;
        const Word& v=inp[id];indexw=id;target=v;
        vector<int> C[6];
        for(auto u:valid){
            int x=inner(u.x,z),y=inner(u.y,z);
            for(int l=0;l<6;l++)if(x==h*v[2*l]&&y==h*v[2*l+1])C[l].push_back(u.digit);
        }
        for(auto& a:C)if(a.empty())abort();
        auto L=makeblock(C,eq),R=makeblock(C+3,0);
        for(const auto& a:L)for(const auto& b:R)analyze(a,b);
    }
}
struct Work{
    int h;
    U rows;
    vector<Item> valid;
    void test(A z){
        U s=0;
        for(U t=rows;t;t&=t-1){
            int i=__builtin_ctzll(t);
            if(abs(inner(z,letters[i]))<=14*h)s|=U(1)<<i;
        }
        if(__builtin_popcountll(s)<4||!full(s))return;
        U mask=0;
        for(auto& e:valid){
            int a=inner(e.x,z)/h,b=inner(e.y,z)/h;
            if(a*a+b*b-a*b>167)continue;
            int k=name0(a,b);
            mask|=U(1)<<names[k];
        }
        for(size_t i=0;i<bits.size();i++)if(!(bits[i]&~mask))real_run(z,h,i,valid);
    }
    void solve(A r){
        if(mod(r,h)!=1)return;
        rows=0;
        for(int i=0;i<40;i++)if(inner(letters[i],r)%h==0)rows|=U(1)<<i;
        if(!full(rows))return;
        valid.clear();
        for(auto e:slots)if(inner(e.x,r)%h==0&&inner(e.y,r)%h==0)valid.push_back(e);
        for(int a=r[0]-37*h;a<=37*h;a+=h)
        for(int b=r[1]==r[0]?a:r[1]-37*h;b<=37*h;b+=h)
        for(int c=r[2]==r[1]?b:r[2]-37*h;c<=37*h;c+=h){
            int d=37*h-a-b-c;
            if(abs(d)>37*h||(r[2]==r[3]&&d<c))continue;
            test({a,b,c,d});
        }
    }
    void run(int y){
        h=y;
        for(int a=0;a<h;a++)for(int b=a;b<h;b++)for(int c=b;c<h;c++){
            int d=(4*h-a-b-c)%h;if(d>=c)solve({a,b,c,d});
        }
    }
};
int main(int argc,char**argv){
    if(argc!=5)abort();
    int first=atoi(argv[3]),last=atoi(argv[4]);
    if(first<1||first>last||last>16)abort();
    piece=atoi(argv[1]);which=atoi(argv[2]);
    if(piece<1||which<0||which>=piece)abort();
    init();init2();
    for(int h=last;h>=first;h--)Work{}.run(h);
    cout<<"counts";
    for(int j=0;j<=5;j++)cout<<" "<<visits[j];
    cout<<endl;
}
