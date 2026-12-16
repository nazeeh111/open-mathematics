// Reconstruct *all* normalized binary-lag candidates after the modular sieve.
// Supply endpoint tiling information from subset sums and actual polynomial support.
#include <array>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <map>
#include <tuple>
using namespace std;
constexpr int M=512,S=9;
struct Matrix { int a,b,c,d; };
using Polynomial=array<Matrix,M>;
int lift(int x){return (x%3+4)%3-1;}
Polynomial product_matrix(int start,int stop,const int* ds,const int* edges){
    Polynomial v{};
    v[0]={1,0,0,1};
    int t=0;
    for(int j=start;j<stop;++j){
        int w=ds[j],e=j+1<stop?edges[j]:0;
        t+=w;
        for(int k=t;k>=0;--k){
            int a=v[k].a,c=v[k].c;
            int b=k<w?0:v[k-w].b,d=k<w?0:v[k-w].d;
            v[k]={a+e*b,b-e*a,c+e*d,d-e*c};
        }
    }
    return v;
}
bool occupied(const Matrix& u){return u.a%3 || u.b%3 || u.c%3 || u.d%3;}
int first_bad_lag(const Polynomial& u,int n,int last,int& value){
    int x[M],y[M];
    for(int i=0;i<n;++i){
        Matrix m=u[i];
        int c=lift(m.a+last*m.b),e=lift(m.c+last*m.d);
        x[i]=c+e;
        y[i]=c-e;
        assert(abs(x[i])==1 && abs(y[i])==1);
    }
    for(int j=1;j<n;++j){
        int sum=0;
        for(int i=0;i<n-j;++i) sum+=x[i]*x[i+j]+y[i]*y[i+j];
        if(sum!=0) {value=sum;return j;}
    }
    return 0;
}

#if defined(NDEBUG)
#error Run with assertions enabled.
#endif
int main(int argc,char **argv) {
    if(argc!=2)return 2;
    ifstream file(argv[1]);
    assert(file);
    map<tuple<int,int,int,int>,int> lag;
    string line;
    int trials=0,raw=0;
    while(getline(file,line)){
        istringstream in(line);
        string kind;in>>kind;
        if(kind=="end")continue;
        assert(kind=="hit");
        int left,right;
        in>>left>>right;
        int ds[S],edge[S],s=1;
        ds[0]=left;
        int h;
        in>>h;
        assert(in);
        for(int next;in>>next;){
            assert(s<S-1);
            ds[s++]=h;h=next;
        }
        ds[s++]=right;
        int n=1;
        for(int i=0;i<s;i++)n+=ds[i];
        assert(n<=M && h>=0 && h<(1<<(s-2)));
        edge[0]=1;
        for(int i=1;i<s-1;i++)edge[i]=((h>>(i-1))&1)?edge[i-1]:-edge[i-1];
        for(int rev=0;rev<2;rev++){
            if(rev){
                reverse(ds,ds+s);reverse(edge,edge+s-1);
                for(int i=0;i<s-1;i++)edge[i]=-edge[i];
            }
            for(int initial=0;initial<2;initial++){
                auto q=product_matrix(0,s,ds,edge);
                for(int j=0;j<n;j++){
                    Matrix m=q[j];
                    assert((m.a%3!=0)+(m.b%3!=0)+(m.c%3!=0)+(m.d%3!=0)==1);
                }
                for(int last:{1,-1}){
                    int val=0;
                    int j=first_bad_lag(q,n,last,val);
                    assert(j && val && val%6==0);
                    lag[make_tuple(s,n,j,val/2)]++;
                    trials++;
                }
                for(int i=0;i<s-1;i++)edge[i]=-edge[i];
            }
        }
        raw++;
    }
    assert(file.eof() && !file.bad() && trials==8*raw && raw);
    for(auto [key,count]:lag){
        auto [s,n,j,v]=key;
        cout<<s<<' '<<n<<' '<<j<<' '<<v<<' '<<count<<'\n';
    }
    cerr<<raw<<" assignments, "<<trials<<" signed orders, all rejected\n";
    return cout?0:2;
}
