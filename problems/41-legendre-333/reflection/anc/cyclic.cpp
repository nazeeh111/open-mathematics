// Solve the mixed power equation on symmetric rows of the second projection.
// Modulo two the two reductions of w give a pair in F_(2^18).
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using U=uint64_t;
using V=uint32_t;
constexpr int n=262143;
const U M=(U(1)<<37)-1;
U val[n],wval[n],g;
int idx[n+1];
U mul(U a,U b){
    U v=0;
    while(b){
        v^=b&1?a:0;b>>=1;
        a=((a<<1)&M)|(a>>36);
    }
    return v&1?v^M:v;
}
int tag(U x){return (x>>1)&n;}
U bit(int i){return (U(1)<<i)|(U(1)<<(37-i));}
void init(){
    U h=bit(1)^bit(4)^1;
    for(int i=1;i<=18;i++)g|=U(1)<<(i*i%37);
    assert((mul(g,g)^g)==(M-1));
    U a=M-1;
    for(int i=0;i<n;i++){
        int m=tag(a);
        assert(m&&(i==0||m!=n)&&!idx[m]);
        idx[m]=i;
        val[i]=a;wval[i]=mul(a,g);
        a=mul(a,h);
    }
    assert(a==val[0]);
}
int loc(int i){i=abs(i)%37;return min(i,37-i);}
struct Eq {
    int t[19],c[18],x[18],k;
    int allowed[4][4]{};int a0[6]{},a1[6]{},r0[4]{0,-1,2,-1},r1[4]{0,-2,1,1};
    long long stats[6]{};
    int trace(int a){
        return (a==1?0:a==2?3:-3);
    }
    void setup(int rank,int lang,int amount){
        k=amount;
        int na;cin>>na;assert(0<na&&na<=6);
        for(int r=0;r<na;r++){
            int a,b,u;cin>>a>>b>>u;
            assert(!(a%2)&&!(b%2)&&0<u&&u<8);a0[r]=a;a1[r]=b;
            for(int q=0;q<3;q++)if(u>>q&1)allowed[q][((a&2)>>1)|(b&2)]|=1<<r;
        }
        for(int &v:t)cin>>v;
        assert(t[0]==4+6*k);
        U target=0;
        for(int i=1;i<=18;i++)if((t[i]-t[0])&1)target|=bit(i);
        assert(target);
        int p=idx[tag(target)];
        assert(target==val[p]);
        int unit=(val[n/3]==g?1:2);
        assert(val[unit==1?n/3:2*n/3]==g);
        for(int i=0;i<n;i++){
            int j=p-i+(p<i?n:0);
            if(j<i)continue; // conjugation of the second word
            U b=val[i]^val[j],a=val[i]^wval[i]^wval[j];
            assert(((a|b)&1)==0);
            if(__builtin_popcount(tag(a|b))!=k)continue;
            if(i%511==0)assert(mul(val[i],val[j])==target);
            ++stats[0];
            int residue=1^(__builtin_parity(tag(a))|(__builtin_parity(tag(b))<<1));
            int target=allowed[unit*(i+2*j)%3][residue];
            if(!target)continue;
            ++stats[4];
            int m=0;
            for(int r=1;r<=18;r++){
                int code=int((a>>r)&1)+2*int((b>>r)&1);
                if(!code)continue;
                c[m]=code;x[m]=r;++m;
            }
            assert(m==k);
            solve(rank,target);
        }
        cout<<"done "<<rank<<" "<<lang<<" "<<k;for(auto y:stats)cout<<" "<<y;cout<<endl;
    }
    void solve(int rank,int target){
        int z[19]{};
        V cols[18]{};
        for(int j=0;j<k;j++){
            z[loc(2*x[j])]+=3;
            z[x[j]]+=2*trace(c[j]);
            for(int l=0;l<j;l++){
                int h=loc(x[j]+x[l]),d=x[j]-x[l];
                int tr=c[j]==c[l]?6:-3;
                z[h]+=tr;z[d]+=tr;
                if(tr%2){
                    V e=(1u<<h)^(1u<<d);
                    cols[j]^=e;cols[l]^=e;
                }
            }
        }
        V y=0;
        for(int h=1;h<=18;h++){
            assert(!((z[h]-t[h])&1));
            if((z[h]-t[h])&2)y|=1u<<h;
        }
        V piv[19]{},where[19]{},basis[19]{};
        int b=0;
        for(int j=0;j<k;j++){
            V a=cols[j],w=1u<<j;
            while(a){
                int i=__builtin_ctz(a);
                if(!piv[i]){piv[i]=a;where[i]=w;break;}
                a^=piv[i];w^=where[i];
            }
            if(!a)basis[b++]=w;
        }
        V mask=0;
        while(y){
            int i=__builtin_ctz(y);if(!piv[i])return;
            y^=piv[i];mask^=where[i];
        }
        ++stats[1];stats[2]+=1<<b;
        for(int i=0;i<(1<<b);i++){
            V key=mask;
            for(int q=i;q;q&=q-1)key^=basis[__builtin_ctz(q)];
            auto s=[&](int l){return (key>>l)&1?-1:1;};
            int d0=2,d1=0;
            for(int j=0;j<k;j++){
                d0+=2*s(j)*r0[c[j]];d1+=2*s(j)*r1[c[j]];
            }
            bool possible=false;
            for(int q=target;q;q&=q-1){
                int j=__builtin_ctz(q);if(d0==a0[j]&&d1==a1[j])possible=true;
            }
            if(!possible)continue;++stats[5];
            int u[19]{};
            for(int j=0;j<k;j++){
                u[loc(2*x[j])]+=3;u[x[j]]+=2*s(j)*trace(c[j]);
                for(int l=0;l<j;l++){
                    int tr=(c[j]==c[l]?6:-3)*s(j)*s(l);
                    u[loc(x[j]+x[l])]+=tr;u[x[j]-x[l]]+=tr;
                }
            }
            bool ok=true;
            for(int h=1;h<=18;h++){assert((u[h]-t[h])%4==0);if(u[h]!=t[h])ok=false;}
            if(ok){
                ++stats[3];
                cout<<"match "<<rank;
                for(int j=0;j<k;j++)cout<<" "<<x[j]<<" "<<c[j]*s(j);
                cout<<endl;
            }
        }
    }
};
int main(){
    init();int i,j,k;
    while(cin>>i>>j>>k){Eq a;a.setup(i,j,k);assert(cin);}
}
