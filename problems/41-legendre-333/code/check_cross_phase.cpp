// Independent alternative using equality indicators on triples.
// Variables are changes along oriented 10-cycles. All three actions
// and all orbit offsets are handled at once. No sign bit masks or probes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
static void require(bool x){if(!x){cerr<<"bad phase system\n";exit(2);}}
static int r3(int x){return (x%3+3)%3;}
using Vec=array<int,24>;
using Rows=array<Vec,36>;
static vector<int> echelon(Rows& m,int cols,int width){
    vector<int> piv;
    for(auto& r:m)for(int j=0;j<width;j++)r[j]=r3(r[j]);
    for(int j=0;j<cols;j++){
        int h=int(piv.size()),k=h;
        while(k<36&&!m[k][j])k++;
        if(k==36)continue;
        piv.push_back(j);
        swap(m[k],m[h]);
        if(m[h][j]==2)for(int l=j;l<width;l++)m[h][l]=r3(-m[h][l]);
        for(int i=h+1;i<36;i++)if(int a=m[i][j])
            for(int l=j;l<width;l++)m[i][l]=r3(m[i][l]-a*m[h][l]);
    }
    return piv;
}
struct Site{int x,off,coeff,t;};
struct Edge{Site left,right;int weight,carry;};
struct Run{
    int n=0,rep[37],place[37],word[3][37]{};
    vector<Edge> terms[36];
    Rows mat{};
    vector<int> piv;
    uint64_t tested=0,passed[3]{};
    Site site(int t,int j){
        int h=t==0?0:t==1?1:-1;
        return {h?rep[j]:n,h?place[j]:0,h,t==2?-1:0};
    }
    void init(const string& s){
        require(s.size()==39);
        int ix[37]{},p=1;
        for(int j=0;j<36;j++,p=p*2%37)ix[p]=j%12;
        ix[0]=12;
        fill(rep,rep+37,-1);
        for(int j=0;j<37;j++){
            for(int t=0;t<3;t++){
                int v=2*(s[3*ix[j]+t]-'0')-3;
                word[t][j]=abs(v)==1?v:0;
            }
            require(word[1][j]==word[2][j]);
            if(!word[1][j]||rep[j]!=-1)continue;
            require(j>0);
            int k=j;
            for(int a=0;a<3;a++,k=k*10%37){
                rep[k]=n;place[k]=a;
            }
            ++n;
        }
        require(n<=11&&n>=8);
        for(int v=0;v<=1;v++)for(int d=1;d<=18;d++){
            int index=18*v+d-1;
            for(int t=0;t<3;t++)for(int j=0;j<37;j++){
                int u=(t+v)%3,k=(j+d)%37;
                int z=word[t][j]*word[u][k];
                if(!z)continue;
                Edge e{site(t,j),site(u,k),z,(t+v)/3};
                terms[index].push_back(e);
                if(!v)continue;
                for(int i=0;i<2;i++){
                    auto a=i?e.right:e.left;
                    if(!a.coeff)continue;
                    int c=(i?z:-z)*a.coeff;
                    if(a.off==2){
                        mat[index][2*a.x]-=c;
                        mat[index][2*a.x+1]-=c;
                    }else mat[index][2*a.x+a.off]+=c;
                }
            }
        }
        piv=echelon(mat,2*n,2*n);
        require(piv.size()==12);
    }
    void test(const Vec& delta){
        tested++;
        if(delta==Vec{})return;
        int step[12][3]{},prior[12][3]{};
        for(int j=0;j<n;j++){
            step[j][0]=delta[2*j];step[j][1]=delta[2*j+1];
            step[j][2]=-step[j][0]-step[j][1];
            prior[j][1]=step[j][0];prior[j][2]=-step[j][2];
        }
        Rows system{};
        for(int k=0;k<36;k++){
            auto& w=system[k];
            for(const Edge& e:terms[k]){
                auto a=e.left,b=e.right;
                int s=b.coeff*step[b.x][b.off]-a.coeff*step[a.x][a.off];
                if(!s)continue;
                int z=s*e.weight;
                // The coefficient for a fixed site is zero, even when indexed by n.
                w[b.x]+=2*b.coeff*z;w[a.x]-=2*a.coeff*z;
                w[n]+=2*(b.coeff*b.off-a.coeff*a.off)*z;
                int c=b.coeff*prior[b.x][b.off]-a.coeff*prior[a.x][a.off];
                w[n+1]+=(2*(c+b.t-a.t-e.carry)+s)*z;
            }
        }
        auto basis=echelon(system,n,n+2);
        for(int g=0;g<3;g++){
            bool ok=true;
            for(int k=int(basis.size());k<36;k++)
                if(r3(g*system[k][n]+system[k][n+1])){ok=false;break;}
            if(ok)passed[g]++;
        }
    }
    void visit(Vec& x,int j,int p){
        if(j<0){require(p<0);test(x);return;}
        if(p>=0&&j==piv[p]){
            int b=0;
            for(int k=j+1;k<2*n;k++)b-=x[k]*mat[p][k];
            x[j]=r3(b);visit(x,j-1,p-1);
        }else for(int b=0;b<3;b++){x[j]=b;visit(x,j-1,p);}
    }
    void show(int i){
        Vec x{};visit(x,2*n-1,int(piv.size())-1);
        for(int g=0;g<3;g++)
            cout<<"check "<<i<<" "<<g<<" "<<n<<" "<<2*n-int(piv.size())<<" "
                <<tested<<" "<<tested-1<<" "<<passed[g]<<endl;
    }
};
int main(){
    string a,b;int i=0;
    while(cin>>a>>b){Run run;run.init(b);run.show(i++);}
    require(i==22);
}
