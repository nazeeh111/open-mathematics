// Independent order-333 check using the three squared side lengths,
// the squared determinant and the possible integer traces.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
static void require(bool ok){if(!ok){cerr<<"trace comparison failed\n";exit(2);}}
using Tile=array<int,9>;
struct Option{
    Tile signs;
    Mask smaller=0,equal=0;
    int n=0;
    int index[3]{},sign[3]{};
};
using Choices=vector<Option>;
static Choices block[39][4];
static int G,H,C,cost;
static int movable(int r){return G==3?1:(G*r)%3;}
static int row(int j){return j<36?j/12:j-36;}
static int col(int j){
    if(j>=36)return 0;
    int k=1;for(int i=0;i<j%12;i++)k=2*k%37;
    return k;
}
static int site(int j,int k){
    int t=row(j)+3*(k%3),u=col(j);
    // The column order is 1,26,10 (relative to the representative).
    for(int i=0;i<k/3;i++)u=26*u%37;
    for(int r=t;r<333;r+=9)if(r%37==u)return r;
    require(false);return -1;
}
static int act(int i){return (i*H+C)%333;}
static void build(int j){
    bool central=j>=36;
    if(central&&!movable(row(j)))return;
    int limit=central?3:9;
    for(int n=1;n<(central?27:19683);n++){
        Option o{};int code=n,s[3]{};
        bool ok=true;
        for(int k=0;k<limit;k++,code/=3){
            int z=code%3;z=z==2?-1:z;
            o.signs[k]=z;
            if(!z)continue;
            if(o.n>=3){ok=false;break;}
            int i=site(j,k);
            for(int w=0;w<o.n;w++)if(act(i)==o.index[w]||act(act(i))==o.index[w])ok=false;
            if(!ok)break;
            o.index[o.n]=i;o.sign[o.n++]=z;s[k/3]+=z;
        }
        if(!ok||(!central&&(s[0]!=s[1]||s[0]!=s[2])))continue;
        int k=0;
        for(int d=0;d<3;d++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int sgn:{1,-1}){
            Tile u{};
            for(int l=0;l<limit;l++){
                int pos=(central?0:3*((l/3+d)%3))+(l%3+a*row(j)+b)%3;
                u[pos]=sgn*o.signs[l];
            }
            if(u<o.signs)o.smaller|=Mask(1)<<k;
            if(u==o.signs)o.equal|=Mask(1)<<k;
            k++;
        }
        require(k==54&&(o.equal&1));
        block[j][o.n].push_back(o);
    }
    if(central)require(block[j][1].size()==6);
    else require(block[j][2].size()==18&&block[j][3].size()==12);
}
static set<int> traces;
static void powers(){
    set<int> possible;
    for(int a=-19;a<=19;a+=2)for(int b=-19;b<=19;b+=2){
        int c=1-a-b;possible.insert(a*a+b*b+c*c);
    }
    for(int e:possible)if(possible.count(446-e))
        for(int m=0;m<=55;m++)for(int j=9;j<=585;j+=8){
            int k=333*333-111*(111+8*m)-9*j+3*e;
            require(k%4==0);
            traces.insert(k/4);
        }
    require(traces.size()==2301&&*traces.begin()==11124&&*traces.rbegin()==24948);
}
using Eval=array<int,216>;
static int freq[216],lengths[6],where[6],blocks;
static const Option* active[6];
static void order(){
    int k=0;bool used[333]{};
    for(int i=332;i>0;i--)if(!used[i]&&gcd(i,333)==1){
        int x=i;
        for(int j=0;j<3;j++){
            require(!used[x]&&!used[333-x]);
            used[x]=used[333-x]=true;
            freq[k++]=x;freq[k++]=333-x;
            x=x*H%333;
        }
        require(x==i);
    }
    require(k==216);
}
template<int P> struct Prime{
    int reciprocal[P]{},root[333]{};
    Eval matrix[333];
    void setup(){
        root[0]=1;
        for(int r=2;r<P;r++){
            for(int i=1;i<333;i++)root[i]=root[i-1]*r%P;
            if(root[332]*r%P==1&&root[9]!=1&&root[111]!=1)break;
        }
        require(root[332]*root[1]%P==1&&root[9]!=1&&root[111]!=1);
        reciprocal[1]=1;
        for(int i=2;i<P;i++)reciprocal[i]=P-P/i*reciprocal[P%i]%P;
        for(int i=1;i<P;i++)require(reciprocal[i]*i%P==1);
        for(int i=0;i<333;i++)for(int j=0;j<216;j++){
            int x=i;for(int k=0;k<j%6/2;k++)x=act(x);
            matrix[i][j]=root[freq[j-j%6+j%2]*x%333];
        }
    }
    // Plant full words of sum one with an affine symmetry whose
    // center differs from the one in the trial. Check the exact trace
    // before testing any unknown signs. A singular residue is skipped.
    void controls()const{
        int ok=0;
        for(int m=0;m<6;m++){
            array<int,333> a{},b{};
            a[0]=-1;
            int left=55;
            for(int i=0;i<333;i++){
                int x=(71*i+43*m)%333,y=H*x%333,z=H*y%333;
                if(x==y||a[x]||!left)continue;
                a[x]=a[y]=a[z]=-1;
                left--;
            }
            require(!left);
            for(int i=0;i<333;i++)b[(i+1+2*m)%333]=a[i]?a[i]:1;
            require(accumulate(b.begin(),b.end(),0)==1);
            auto energy=[&](int r){
                int s=0;
                for(int j=0;j<r;j++){int v=0;for(int i=j;i<333;i+=r)v+=b[i];s+=v*v;}
                return s;
            };
            int expected=333*333-111*energy(111)-9*energy(9)+3*energy(3);
            Eval e{};
            for(int i=0;i<333;i++)if(b[i]<0)for(int j=0;j<216;j++)e[j]-=matrix[i][j];
            int got=calculate(e);
            if(got==-1)continue;
            require(got>=0&&expected%4==0&&expected/4%P==got);
            ok++;
        }
        require(ok>=2);
    }
    // Return -2 for impossibility, -1 to try another field, or
    // the residue of the trace. The signed vertical differences
    // are evaluated by an ordinary character, not by complex rounding.
    int residue()const{
        Eval f{};
        for(int i=0;i<blocks;i++){
            const auto& a=*active[i];
            for(int j=0;j<a.n;j++){
                const auto& c=matrix[a.index[j]];
                if(a.sign[j]==1)for(int h=0;h<216;h++)f[h]+=c[h];
                else for(int h=0;h<216;h++)f[h]-=c[h];
            }
        }
        return calculate(f);
    }
    int calculate(const Eval& f)const{
        int sum=0;
        for(int j=0;j<216;j+=6){
            int a=(f[j+2]-f[j])%P,b=(f[j+3]-f[j+1])%P;
            int c=(f[j+4]-f[j+2])%P,d=(f[j+5]-f[j+3])%P;
            int t=(a*d-b*c)%P;
            int z=int(int64_t(a+c)*(b+d)%P);
            int n=(a*b%P)*(c*d%P)%P*z%P;
            if(!t)return n?-2:-1;
            int inv=reciprocal[t*t%P];
            sum-=n*inv%P;
        }
        return (6*sum%P+P)%P;
    }
};
static Prime<25309> p;
static Prime<23977> q;
static Prime<7993> r;
static Prime<10657> s;
static Prime<6661> t;
static Mask expanded,nshapes,visited,first,survive;
static void leaf(){
    visited++;
    int x=p.residue();
    if(x==-2||(x>=0&&!traces.count(x)))return;
    first++;
    int y=q.residue();
    if(y==-2)return;
    if(y>=0){if(y<11124)y+=23977;if(!traces.count(y)||(x!=-1&&x!=y))return;x=y;}
    int a=r.residue(),b=s.residue(),c=t.residue();
    if(a==-2||b==-2||c==-2)return;
    for(int u:traces){
        if((x==-1||x==u)&&(a==-1||a==u%7993)&&(b==-1||b==u%10657)&&(c==-1||c==u%6661)){
            survive++;
            cout<<"keep "<<G<<" "<<cost<<" "<<u;
            for(int i=0;i<blocks;i++)for(int j=0;j<active[i]->n;j++)cout<<" "<<active[i]->index[j]<<" "<<active[i]->sign[j];
            cout<<"\n";
            return;
        }
    }
}
static void extend(int k,Mask stabilizer){
    if(k==blocks){leaf();return;}
    for(const auto& e:block[where[k]][lengths[k]]){
        if(e.smaller&stabilizer)continue;
        active[k]=&e;
        extend(k+1,e.equal&stabilizer);
    }
}
static array<int,39> shape;
static bool leader(){
    for(int a=1;a<=(G==3?1:2);a++)for(int b=0;b<((G==1||G==2)?1:3);b++)for(int j=0;j<12;j++){
        for(int k=38;k>=0;k--){
            int t=(a*row(k)+b)%3;
            int l=k>=36?36+t:12*t+(k+j)%12;
            if(shape[l]<shape[k])break;
            if(shape[l]>shape[k])return false;
        }
    }
    return true;
}
static void arrange(int k,int n,int left){
    if(!left){
        Mask size=1;for(int i=0;i<blocks;i++)size*=block[where[i]][lengths[i]].size();
        expanded+=size;
        if(!leader())return;
        nshapes++;
        extend(0,(Mask(1)<<54)-1);return;
    }
    if(k<3)arrange(k+1,35,left);
    if(left<k)return;
    for(int j=n;j>=0;j--)if(!block[j][k].empty()&&!shape[j]){
        where[blocks]=j;lengths[blocks++]=k;shape[j]=k;
        arrange(k,j-1,left-k);
        shape[j]=0;blocks--;
    }
}
int main(int argc,char**argv){
    require(argc==3);G=atoi(argv[1]);cost=atoi(argv[2]);
    require(G>=0&&G<=3&&cost>0&&cost<=8);
    H=10+111*(G%3);C=G==3?111:0;
    powers();order();
    for(int j=0;j<39;j++)build(j);
    p.setup();q.setup();r.setup();s.setup();t.setup();
    if(cost==1){p.controls();q.controls();r.controls();s.controls();t.controls();}
    arrange(1,38,cost);
    cout<<"trace "<<G<<" "<<cost<<" "<<expanded<<" "<<nshapes<<" "<<visited<<" "<<first<<" "<<survive<<endl;
}
