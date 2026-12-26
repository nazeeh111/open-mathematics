// Harmonic column search. Each column is a pair in Q(zeta_9).
// Assume the columns are symmetric in j and the real parts of all
// Hermitian products are rational. Lift all modular solutions to labels.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=uint32_t;
using Z=uint64_t;
static constexpr int N=19683;
static constexpr U M=(U(1)<<19)-1,F=M>>1;
#define need(b) do{if(!(b)){cerr<<"check "<<__LINE__<<'\n';exit(2);}}while(false)
struct T{U a=0,b=0;};
static T add(T x,T y){
    U u=x.a^y.a,v=x.b^y.b;
    return {(u&~v)|(x.b&y.b),(v&~u)|(x.a&y.a)};
}
static T minus3(T x){return {x.b,x.a};}
static T neg(T x){return minus3(x);}
static int get(T x,int j){return int(x.a>>j&1)-int(x.b>>j&1);}
static int absidx(int i){i=(i%37+37)%37;return min(i,37-i);}
static int mod(int i){return (i%3+3)%3;}
struct Pair{int a,b,k;};
struct Field {
    int sq[N]{},frob[N]{},trace[N]{},D[19]{},powx[N]{};
    T full[N],twice[N];vector<Pair> all;
    // Low trit first. x^9=2281 in base 3.
    static int add0(int x,int y){
        int s=0;for(int t=1;t<N;t*=3){s+=t*((x+y)%3);x/=3;y/=3;}
        return s;
    }
    static int neg0(int x){return add0(x,x);}
    int mul(int x,int y)const{
        int s=0;
        while(y){
            if(y%3)s=add0(s,y%3==1?x:neg0(x));
            x=powx[x];y/=3;
        }
        return s;
    }
    void init(){
        constexpr int A=2281;
        for(int i=0;i<N;i++){
            int k=i*3;
            powx[i]=add0(k%N,k<N?0:k<2*N?A:neg0(A));
        }
        D[0]=2;D[1]=3;
        for(int i=2;i<19;i++)D[i]=add0(powx[D[i-1]],neg0(D[i-2]));
        need(D[9]==A&&add0(powx[D[18]],neg0(D[17]))==D[18]);
        vector<vector<int>> rev(N);
        for(int x=0;x<N;x++){
            sq[x]=mul(x,x);frob[x]=mul(x,sq[x]);rev[sq[x]].push_back(x);
            need(rev[sq[x]].size()<=2);
        }
        for(int x=0;x<N;x++){
            int s=0,v=x;
            for(int t=0;t<9;t++){
                s=add0(s,v);v=frob[v];if(t==2&&x==3)need(v!=x);
            }
            need(v==x&&s<3);
            if(x){int k=x;for(int l=0;l<9;l++)k=frob[k];need(k==x);}
            trace[x]=s;
        }
        for(int x=0;x<N;x++){
            for(int j=0;j<19;j++){
                int r=trace[mul(x,D[j])],s=trace[mul(x,D[absidx(2*j)])];
                U bit=U(1)<<j;
                if(r==1)full[x].a|=bit;
                if(r==2)full[x].b|=bit;
                if(s==1)twice[x].a|=bit;
                if(s==2)twice[x].b|=bit;
            }
            for(int y:rev[add0(2,neg0(sq[x]))]){
                int a=x,b=y,k=a*N+b;
                for(int z=0;z<9;z++){
                    a=frob[a];b=frob[b];k=min(k,a*N+b);
                }
                all.push_back({x,y,k});
            }
        }
        need(all.size()==N+1);
        // Orthogonality test at both primitive orbits on a basis.
        for(int k=0,p=1;k<9;k++,p*=3)for(int t:{1,2}){
            auto u=t==1?full[p]:twice[p];
            int a=0,b=0;
            for(int j=0;j<19;j++){
                int v=get(u,j);
                for(int i=0;i<mod(v);i++){
                    a=add0(a,j?D[j]:1);b=add0(b,j?D[absidx(2*j)]:1);
                }
            }
            need(a==(t==1?p:0)&&b==(t==1?0:p));
        }
    }
}field;
// c_i denotes T^i+T^{-i} for 1<=i<=18 and c_0 denotes 1.
// Work in the quotient by Phi_37 over F2.
static U pro[19][19];
static U digit(int j){int i=absidx(j);return i?(1u<<(i-1)):0;}
static void table(){
    for(int i=0;i<=18;i++)for(int j=0;j<=18;j++)
        pro[i][j]=i&&j?digit(i+j)^digit(i-j):(i+j?digit(i+j):F);
}
struct Reduce {
    U col[18]{},path[18]{},kernel[40]{};
    int free=0;
    void insert(U x,U y){
        while(x){
            int i=__builtin_ctz(x);
            if(!col[i]){col[i]=x;path[i]=y;return;}
            x^=col[i];y^=path[i];
        }
        kernel[free++]=y;
    }
    bool find(U x,U& y)const{
        y=0;
        while(x){
            int i=__builtin_ctz(x);
            if(!col[i])return false;
            x^=col[i];y^=path[i];
        }
        return true;
    }
};
struct Group {
    int c,n;
    int B[8][8]{},w[8]{},orientation[8]{},cnt[5]{},choice[5][3]{},wt[5]{};
    string code[8];
    Z words=0,eligible=0,assign=0,tries=0,affine=0,integral=0,success=0,maxfree=0;
    void read(){
        need(bool(cin>>c>>n)&&n>=4&&n<=6);
        fill(wt,wt+5,-1);
        for(int i=0;i<n;i++){
            need(bool(cin>>code[i])&&code[i].size()==6);
            int a=0,b=0;
            for(int k=0;k<6;k++){
                int z=code[i][k]-'0';need(z>=0&&z<=6);
                if(z){w[i]++;(k<3?a:b)+=z>3?-1:1;}
            }
            a=mod(a);b=mod(b);if(a==2)a=-1;if(b==2)b=-1;
            need(a||b);int type=!a?1:!b?0:a==b?2:3;
            orientation[i]=a?a:b;
            need(cnt[type]<3&&(wt[type]<0||wt[type]==w[i]));
            wt[type]=w[i];choice[type][cnt[type]++]=i;
        }
        wt[4]=0;choice[4][0]=n;cnt[4]=1;orientation[n]=1;code[n]="000000";
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)need(bool(cin>>B[i][j]));
        for(int i=0;i<=n;i++)need(w[i]*2==B[i][i]);
    }
    int type[19],sgn[19],cur[19],slots[19],freet[19],p=0,q=0;
    void exact(){
        affine++;
        int v[19];
        for(int j=0;j<=18;j++)v[j]=orientation[cur[j]]*sgn[j];
        auto at=[&](int i,int j){return v[i]*v[j]*B[cur[i]][cur[j]];};
        for(int d=1;d<=18;d++){
            int amount=w[cur[d]];
            // For lag 2d the pair with midpoint zero is (d,-d).
            for(int l=1;l<=18;l++)amount+=at(absidx(d+l),absidx(l-d));
            if(amount)return;
        }
        integral++;
        cout<<"harmonic "<<c;
        for(int j=0;j<=18;j++)cout<<" "<<v[j]*(1+cur[j]);
        cout<<endl;success++;
    }
    void tail(){
        tries++;
        U rhs=F;
        for(int i=0;i<=18;i++){
            if(w[cur[i]]&1)rhs^=pro[i][i];
            for(int j=0;j<i;j++)if(B[cur[i]][cur[j]]&1)rhs^=pro[i][j];
        }
        int indices[38],options[38],m=0;
        Reduce r{};
        for(int l=0;l<q;l++){
            int i=freet[l],h=type[i];
            for(int a=1;a<cnt[h];a++){
                int b=choice[h][a];
                U delta=0;
                for(int j=0;j<19;j++)if(j!=i&&((B[cur[i]][cur[j]]^B[b][cur[j]])&1))delta^=pro[i][j];
                need(m<32);indices[m]=i;options[m]=b;
                r.insert(delta,U(1)<<m);
                m++;
            }
        }
        U y;
        if(!r.find(rhs,y))return;
        maxfree=max(maxfree,Z(r.free));need(r.free<30);
        for(int k=0;k<(1<<r.free);k++){
            if(k)y^=r.kernel[__builtin_ctz(k)];
            bool good=true;
            for(U z=y;z;z&=z-1){
                int j=__builtin_ctz(z),i=indices[j];
                if(cur[i]!=choice[type[i]][0]){good=false;break;}
                cur[i]=options[j];
            }
            if(good)exact();
            for(int l=0;l<q;l++){int i=freet[l];cur[i]=choice[type[i]][0];}
        }
    }
    void visit(int k){
        if(k==p){tail();return;}
        int i=slots[k],h=type[i];
        for(int r=0;r<cnt[h];r++){
            cur[i]=choice[h][r];visit(k+1);
        }
    }
    void consider(T x,T y,U a,U b,U e,U f,U z){
        words++;
        const U mask[5]={a,b,e,f,z};
        int total=0,num[5];
        for(int i=0;i<5;i++){
            if(mask[i]&&!cnt[i])return;
            num[i]=__builtin_popcount(mask[i]);
            total+=wt[i]*(2*num[i]-int(mask[i]&1));
        }
        if(total!=167)return;
        eligible++;Z many=1;
        for(int i=0;i<5;i++)for(int k=0;k<num[i];k++)many*=cnt[i];
        assign+=many;
        q=p=0;
        // For the two nonisotropic lists, either fix one of two types
        // or fix the entire group of three diagonal labels first.
        int early=c==21?3:c==1?(num[2]<num[3]?2:3):-1;
        for(int h=0;h<5;h++)for(U t=mask[h];t;t&=t-1){
            int i=__builtin_ctz(t);
            cur[i]=choice[h][0];type[i]=h;
            sgn[i]=h==4?1:h==1?get(y,i):get(x,i);
            if(cnt[h]>1){
                if(h==early)slots[p++]=i;
                else freet[q++]=i;
            }
        }
        visit(0);
    }
    void validate(){
        for(int early:c==21?vector<int>{3}:c==1?vector<int>{2,3}:vector<int>{-1}){
            for(int l=0;l<4;l++)if(l!=early)for(int k=0;k<4;k++)if(k!=early)
            for(int x=1;x<cnt[l];x++)for(int y=1;y<cnt[k];y++){
                int a=choice[l][0],b=choice[l][x],c0=choice[k][0],d=choice[k][y];
                need(!((B[a][c0]^B[b][d]^B[a][d]^B[b][c0])&1));
            }
        }
    }
};
static vector<Group> groups;
int main(int argc,char**argv){
    need(argc==3);
    int low=atoi(argv[1]),hi=atoi(argv[2]);
    need(0<=low&&low<hi&&hi<=2196);
    field.init();table();
    int n;need(bool(cin>>n)&&n==7);
    groups.resize(n);
    for(auto& g:groups){g.read();g.validate();}
    clock_t start=clock();
    int t=0;U visited=0,goods=0;
    for(auto [i,j,k]:field.all){
        if(k!=i*N+j)continue;
        int tag=t++;
        if(tag<low||tag>=hi)continue;
        T u=add({M,0},field.full[i]),v=add({M,0},field.full[j]);
        for(auto [r,s,h]:field.all){
            if(h<k)continue;
            T x=add(u,field.twice[r]),y=add(v,field.twice[s]);
            visited++;
            U a=x.a|x.b,b=y.a|y.b,z=(a|b)^M;
            if((z&1)||__builtin_popcount(z)>1)continue;
            if(2*__builtin_popcount(a^b)-int((a^b)&1)>18-10*__builtin_popcount(z))continue;
            goods++;
            U pos=(x.a&y.a)|(x.b&y.b),opp=(x.a&y.b)|(x.b&y.a);
            for(auto& g:groups){
                g.consider(x,y,a&~b,b&~a,pos,opp,z);
                g.consider(x,neg(y),a&~b,b&~a,opp,pos,z);
                g.consider(y,x,b&~a,a&~b,pos,opp,z);
                g.consider(y,neg(x),b&~a,a&~b,opp,pos,z);
            }
        }
    }
    need(t==2196);
    for(auto& g:groups)cout<<"group "<<g.c<<" "<<g.words<<" "<<g.eligible<<" "<<g.assign<<" "<<g.tries<<" "<<g.affine<<" "<<g.integral<<" "<<g.maxfree<<" "<<g.success<<endl;
    cout<<"records "<<low<<" "<<hi<<" "<<visited<<" "<<goods<<endl;
    cerr<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
}
