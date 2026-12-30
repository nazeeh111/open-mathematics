// Final symmetric lift at order 111. The input contains targets and
// independently allowed row totals and norm images, never any search result.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=(1<<18)-1; // identity of the field in the E_j basis
int elt[N],idx[N+1],timesW[N+1],W;
inline int col(int k){
    if(k<0)k=-k;
    return k>18?37-k:k;
}
inline int E(int k){return k==0?0:1<<(col(k)-1);}
int multiply(int a,int b){
    int x=0;
    for(int u=a;u;u&=u-1)for(int v=b;v;v&=v-1){
        int i=__builtin_ctz(u)+1,j=__builtin_ctz(v)+1;
        x^=E(i+j)^E(i-j);
    }
    return x;
}
void initialize(){
    fill(idx,idx+N+1,-1);
    W=0;
    for(int i=1;i<=18;i++)W|=E(i*i%37);
    assert(multiply(W,W)==(W^N));
    int a=N;
    for(int k=0;k<N;k++){
        assert(a&&idx[a]<0);
        elt[k]=a;idx[a]=k;
        a=multiply(26,a);   // E_2 + E_4 + E_5
    }
    assert(a==N);
    for(int k=1;k<=N;k++)timesW[k]=elt[(idx[k]+idx[W])%N];
}
struct Total { int a,b,r; };
struct Ring { int a,b; };
const Ring unit[4]={{0,0},{-1,-2},{2,1},{-1,1}};
int tr(Ring x,Ring y){return 2*x.a*y.a+2*x.b*y.b-x.a*y.b-x.b*y.a;}
struct Trial{
    int i,k,t[19];
    vector<Total> rows;
    int allowed[4][4]{};
    long long count[6]{};

    void test(int a,int b,int z){
        int pos[18],d[18],m=0;
        int coeff[19]{},matrix[18]{};
        for(int j=0;j<18;j++){
            int v=((a>>j)&1)+2*((b>>j)&1);
            if(!v)continue;
            int h=j+1;
            pos[m]=h;d[m]=v;
            coeff[h]+=2*tr({1,0},unit[v]);
            coeff[col(2*h)]+=3;
            for(int q=0;q<m;q++){
                int x=tr(unit[v],unit[d[q]]);
                int pair[2]={h-pos[q],col(h+pos[q])};
                for(int l:pair){
                    coeff[l]+=x;
                    if(x%2)matrix[l-1]^=(1<<m)|(1<<q);
                }
            }
            ++m;
        }
        assert(m==k);
        for(int i=0;i<18;i++){
            int diff=t[i+1]-coeff[i+1];
            assert(diff%2==0);
            if(diff%4)matrix[i]|=1<<k;
        }
        // Eliminate the equations by rows, leaving the right side at bit k.
        int rank=0,pivot[18],freecol[18],dim=0;
        for(int p=0;p<k;p++){
            int r=rank;
            while(r<18&&!(matrix[r]&(1<<p)))r++;
            if(r==18){freecol[dim++]=p;continue;}
            swap(matrix[rank],matrix[r]);
            pivot[rank]=p;
            for(int j=0;j<18;j++)if(j!=rank&&(matrix[j]&(1<<p)))
                matrix[j]^=matrix[rank];
            ++rank;
        }
        for(int j=rank;j<18;j++)if(matrix[j])return;
        count[2]++;
        count[3]+=1<<dim;
        for(int q=0;q<(1<<dim);q++){
            int x=1<<k;
            for(int j=0;j<dim;j++)x|=((q>>j)&1)<<freecol[j];
            for(int j=0;j<rank;j++)x|=__builtin_parity(x&matrix[j])<<pivot[j];
            int h=2,l=0;
            Ring word[37]{};
            word[0]={2,0};
            for(int j=0;j<k;j++){
                int f=x&(1<<j)?-1:1;
                Ring y={unit[d[j]].a*f,unit[d[j]].b*f};
                int s=pos[j];
                word[s]=word[37-s]=y;
                h+=2*y.a;l+=2*y.b;
            }
            bool yes=false;
            for(auto u:rows)if(u.a==h&&u.b==l&&u.r==z)yes=true;
            if(!yes)continue;
            count[4]++;
            // Compare all entries in the two integral coordinates directly.
            bool match=true;
            for(int s=0;s<=18;s++){
                int v=0,w=0;
                for(int r=0;r<37;r++){
                    auto lhs=word[r],rhs=word[(r+s)%37];
                    v+=lhs.a*(rhs.a-rhs.b)+lhs.b*rhs.b;
                    w+=lhs.b*rhs.a-lhs.a*rhs.b;
                }
                assert(!w&&(v-t[s])%4==0);
                if(v!=t[s]){match=false;break;}
            }
            if(match)++count[5];
        }
    }
    void run(){
        for(int &v:t)cin>>v;
        assert(t[0]==4+6*k&&k>=0&&k<=18);
        int s;cin>>s;assert(s>0&&s<=18);
        for(int j=0;j<s;j++){
            Total r;cin>>r.a>>r.b>>r.r;
            assert(cin&&r.a%2==0&&r.b%2==0&&r.r>=1&&r.r<=3);
            rows.push_back(r);
            int m=((r.a/2+36)%2)+2*((r.b/2+36)%2);
            allowed[r.r][m]=1;
        }
        int y=0;
        for(int j=1;j<=18;j++)if((t[j]-t[0])%2)y^=E(j);
        assert(y);
        int p=idx[y];
        // All pairs modulo conjugation. Iteration is in the ordinary binary
        // coefficient order, not in increasing powers of the generator.
        for(int u=1;u<=N;u++){
            int r=idx[u];
            int j=p<r?p-r+N:p-r;
            int v=elt[j];
            if(v<u)continue;
            int b=v^u,a=u^timesW[b];
            if(__builtin_popcount(a|b)!=k)continue;
            ++count[0];
            int g=elt[(r+2*j)%3*(N/3)];
            assert(g==N||g==W||g==(W^N));
            int z=g==N?1:g==W?2:3;
            int l=(1-__builtin_parity(a))+2*__builtin_parity(b);
            if(!allowed[z][l])continue;
            ++count[1];
            test(a,b,z);
        }
        cout<<i;
        for(auto x:count)cout<<" "<<x;
        cout<<'\n';
        assert(count[5]==0);
    }
};
int main(){
    initialize();int i,k;
    while(cin>>i>>k){
        Trial a;a.i=i;a.k=k;a.run();
    }
    assert(cin.eof());
}
