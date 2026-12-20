// Recompute both marginal differences by half words and a residue test
// modulo 61 with 49-bit sets. Takes the same job format as reflect_v.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Word=array<int,13>;
using Id=uint64_t;
void ensure(bool b){if(!b){cerr<<"Failed reflection list check\n";exit(3);}}
constexpr int mod=61;
int cls[37],rep[6],xval[12],yval[12],inv[mod];
int lag[6][12][6],rsum,rcenter,cases;
int target[5],center[5],filter[5];
Id base,legal,kept[5];
unordered_set<Id> permitted;
static inline int tr(int x){return (x+64*mod)%mod;}
static Id signature(const int *values,int sign) {
    Id v=~Id(0);
    for(int i=0;i<6;i++){
        Id key=0;
        for(int j=0;j<6;j++)key=(key<<9)+(167+sign*values[(i+j)%6]);
        v=min(v,key);
    }
    return v;
}
static Id pack(const Word& a){
    Id key=0;
    for(int i=12;i>=0;--i)key=(key<<3)+a[i]+3;
    return key;
}
static void record(const Word& r,const Word& p,int opt){
    int weight=p[12],energy=0;
    for(int i=0;i<13;i++){
        if(i!=12)weight+=3*p[i];
        energy+=(i==12?1:3)*(p[i]*p[i]+r[i]*r[i]-p[i]*r[i]);
    }
    if(energy>163||weight!=target[opt])return;
    int f[6]{};
    int d=1;
    for(int j=0;j<6;j++,d=2*d%37){
        int diff=0;
        for(int n=0;n<37;n++){
            int h=cls[n],k=cls[(n+d)%37];
            diff+=p[h]*r[k]-p[k]*r[h];
            f[j]+=p[h]*(p[k]-r[k])+r[h]*r[k];
        }
        if(diff)return;
        ensure(abs(f[j])<=163);
    }
    for(int h=0;h<6;h++){
        int64_t power=energy*1000000;
        for(int j=0;j<6;j++)power+=int64_t(f[j])*(xval[(j+h)%12]+xval[(j+h+6)%12]);
        if(power>167006100)return;
    }
    if(p==Word{}||p==r){
        ensure(filter[opt]);
        if(!permitted.count(signature(f,1)))return;
    }
    ++kept[opt];
    cout<<"v "<<opt<<" "<<pack(r)<<" "<<pack(p)<<" "<<signature(f,-1)<<"\n";
}
// Solve over F_61 in an order independent of the main solver.
// The first seven positions in order[] become pivot positions.
struct Test{
    int mat[7][17]{},order[12],L[12],H[12];
    Word p{};
    void system(const Word& r){
        int n=0;
        for(int k=0;k<=3;k++)for(int i=11;i>=0;i--)if(abs(r[i])==k)order[n++]=i;
        for(int j=0;j<12;j++){
            mat[0][j]=1;
            for(int i=1;i<7;i++){
                const int *a=lag[i-1][j];
                mat[i][j]=tr((r[a[0]]-r[a[3]])+(r[a[1]]-r[a[4]])+(r[a[2]]-r[a[5]]));
            }
        }
        for(int h=0;h<cases;h++){
            mat[0][12+h]=tr((target[h]-center[h])/3);
            for(int i=1;i<7;i++)
                mat[i][12+h]=tr(center[h]*(r[cls[37-rep[i-1]]]-r[cls[rep[i-1]]]));
        }
        for(int i=0;i<7;i++){
            int k=i,b=0;
            do{
                ensure(k<12);
                b=i;while(b<7&&!mat[b][order[k]])++b;
                if(b<7)break;
                ++k;
            }while(true);
            swap(order[i],order[k]);
            swap(mat[i],mat[b]);
            int col=order[i],scale=inv[mat[i][col]];
            for(int j=0;j<12+cases;j++)mat[i][j]=mat[i][j]*scale%mod;
            for(int h=0;h<7;h++)if(h!=i){
                int factor=mod-mat[h][col];
                for(int j=0;j<12+cases;j++)mat[h][j]=(mat[h][j]+factor*mat[i][j])%mod;
            }
        }
        for(int i=0;i<12;i++){
            int g=r[order[i]];L[i]=max(-3,g-3);H[i]=min(3,g+3);
        }
    }
    void apply(const Word& r){
        system(r);
        Id bits[2][mod]{};
        int first[49],second[49];
        // A bit names one assignment of two free coordinates.
        // Each of two pivot intervals gives a set for each residual target.
        int z=0;
        for(int a=L[7];a<=H[7];a++)for(int b=L[8];b<=H[8];b++,z++){
            first[z]=a;second[z]=b;
            for(int j=0;j<2;j++){
                int v=tr(a*mat[j][order[7]]+b*mat[j][order[8]]);
                for(int u=L[j];u<=H[j];u++)bits[j][tr(v+u)]|=Id(1)<<z;
            }
        }
        for(int c=L[9];c<=H[9];c++)for(int d=L[10];d<=H[10];d++)for(int e=L[11];e<=H[11];e++){
            int v=c*mat[0][order[9]]+d*mat[0][order[10]]+e*mat[0][order[11]];
            int w=c*mat[1][order[9]]+d*mat[1][order[10]]+e*mat[1][order[11]];
            for(int h=0;h<cases;h++){
                Id options=bits[0][tr(mat[0][12+h]-v)]&bits[1][tr(mat[1][12+h]-w)];
                while(options){
                    int k=__builtin_ctzll(options);options&=options-1;
                    int a=first[k],b=second[k],j=6;
                    for(;j>=0;j--){
                        auto q=mat[j];
                        int value=tr(q[12+h]-a*q[order[7]]-b*q[order[8]]-c*q[order[9]]
                                     -d*q[order[10]]-e*q[order[11]]+3)-3;
                        if(value<L[j]||value>H[j])break;
                        p[order[j]]=value;
                    }
                    if(j<0){
                        p[order[7]]=a;p[order[8]]=b;p[order[9]]=c;
                        p[order[10]]=d;p[order[11]]=e;p[12]=center[h];
                        record(r,p,h);
                    }
                }
            }
        }
    }
};
struct Half{
    int minval,energy,sum;
    int coeff[6],re[6],im[6];
    Id code;
};
vector<Half> endblock[37][7];
static Half half(int k){
    Half h{};h.minval=4;
    for(int i=0;i<6;i++){
        int x=k%7-3;k/=7;
        h.minval=min(h.minval,x);
        h.coeff[i]=x;h.sum+=x;h.energy+=x*x;
        h.code=(h.code<<3)+(x+3);
        for(int j=0;j<6;j++){h.re[j]+=x*xval[i+j];h.im[j]+=x*yval[i+j];}
    }
    return h;
}
void visit(){
    int s=(rsum-rcenter)/3;
    Word r{};r[12]=rcenter;
    for(int i=0;i<117649;i++){
        Half u=half(i);
        endblock[18+u.sum][3+u.minval].push_back(u);
    }
    for(int i=0;i<117649;i++){
        Half a=half(i);
        if(a.minval!=a.coeff[0]||abs(s-a.sum)>18)continue;
        copy(a.coeff,a.coeff+6,r.begin());
        for(int j=3+a.minval;j<=6;j++)for(const Half& b:endblock[18+s-a.sum][j]){
            if(3*(a.energy+b.energy)+rcenter*rcenter>222)continue;
            Id v=(a.code<<18)|b.code;
            bool ok=true;
            Id z=v;
            for(int k=1;k<=11;k++){
                z=((z<<3)&((Id(1)<<36)-1))|(z>>33);
                if(z<v){ok=false;break;}
            }
            if(!ok)continue;
            ++base;
            for(int k=0;k<6;k++){
                int64_t X=a.re[k]+b.re[k]+1000000*rcenter,Y=a.im[k]-b.im[k];
                if(X*X+Y*Y>14925000LL*14925000){ok=false;break;}
            }
            if(!ok)continue;
            ++legal;copy(b.coeff,b.coeff+6,r.begin()+6);
            Test t;t.apply(r);
        }
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n,c[333];
    ensure(bool(cin>>n)&&n==25846028);
    for(int& t:c)ensure(bool(cin>>t));
    cls[0]=12;
    for(int i=0,j=1;i<36;i++,j=j*2%37){
        cls[j]=i%12;
        int64_t t=c[9*j];
        ensure(t==c[333-9*j]);
        int a=0;
        for(int b=1<<19;b;b>>=1)if(t*t+int64_t(a+b)*(a+b)<=1000000000000LL)a+=b;
        xval[i%12]+=int(t);yval[i%12]+=j<19?a:-a;
    }
    for(int i=0;i<12;i++)ensure(xval[i]==xval[(i+6)%12]&&yval[i]==-yval[(i+6)%12]);
    bool seen[6]{};int used=0;
    for(int t=1;t<=18;t++)if(!seen[cls[t]%6]){
        seen[cls[t]%6]=true;rep[used]=t;
        int counts[12]{};
        for(int u=1;u<=36;u++){
            int *a=lag[used][cls[u]];
            int offset=counts[cls[u]]++;
            a[offset]=cls[(u+t)%37];a[offset+3]=cls[(u+37-t)%37];
        }
        ++used;
    }
    ensure(used==6);
    for(int i=1;i<mod;i++){
        for(int j=1;j<mod;j++)if(i*j%mod==1)inv[i]=j;
        ensure(inv[i]);
    }
    ensure(bool(cin>>rsum>>rcenter>>cases)&&cases>=1&&cases<=5&&(rsum-rcenter)%3==0);
    for(int i=0;i<cases;i++){
        ensure(bool(cin>>target[i]>>center[i]>>filter[i])&&(target[i]-center[i])%3==0);
    }
    ensure(bool(cin>>n)&&n>=0);
    for(int i=0;i<n;i++){Id id;ensure(bool(cin>>id));permitted.insert(id);}
    visit();
    cout<<"done "<<rsum<<" "<<rcenter<<" "<<base<<" "<<legal;
    for(int i=0;i<cases;i++)cout<<" "<<kept[i];
    cout<<"\n";
}
