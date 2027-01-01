// Reuse the positive half-plane amplitudes and compute a different gluing observable.
#define main legacy_loops_command
#include "loops.cpp"
#undef main
using namespace std;
void profiles(int k,double n,const Basis& B){
    int m=2*k;
    vector<pair<int,int>> rows(m,{0,4*k-1});
    auto a=half(B,n,rows);
    vector<vector<state>> classes(1<<m);
    for(size_t i=0;i<a.size();i++)if(a[i]>0){
        state t{};t.z=a[i];int stk[16],top=0;unsigned mask=0;
        for(int p=0;p<m;p++){
            int s=symbol(B.word[i],p);
            if(s==1)stk[top++]=p;
            if(s==2){
                int j=stk[--top];t.mate[j]=p;t.mate[p]=j;
            }
            if(s)mask|=1u<<p;
        }
        assert(top==0 && !(mask&1));
        classes[mask].push_back(t);
    }
    double den=0.,ans[16]={};
    double nn[10]={1.};for(int i=1;i<10;i++)nn[i]=n*nn[i-1];
    for(unsigned code=0;code<classes.size();code++){
        auto& cur=classes[code];
        for(size_t i=0;i<cur.size();i++){
            double total=0.,line[16]={};
            for(size_t j=0;j<=i;j++){
                unsigned rem=code,highlight=0;
                int cycles=0;
                while(rem){
                    int z=__builtin_ctz(rem),q=z;
                    unsigned component=0;
                    do{
                        int u=cur[i].mate[q];component|=(1u<<q)|(1u<<u);
                        q=cur[j].mate[u];
                    }while(q!=z);
                    assert((rem&component)==component);
                    rem^=component;cycles++;
                    if(component&2u)highlight=component;
                }
                const double w=cur[i].z*cur[j].z*(i==j?1.:2.);
                total+=w*nn[cycles];
                if(highlight){
                    double r=w*nn[cycles-1];
                    for(int p=1;p<=m-2;p++)
                        if(__builtin_parity(highlight&((1u<<(p+1))-1)))line[p]+=r;
                }
            }
            for(int j=1;j<=m-2;j++)ans[j]+=line[j];
            den+=total;
        }
    }
    if(n==0.)assert(den==1.);
    for(int j=1;j<=m-2;j++){
        assert(ans[j]>0.);
        cout<<k<<','<<n<<','<<j<<','<<den<<','<<ans[j]/den<<'\n';
    }
    cout.flush();
}
int main(int argc,char** argv){
    int top=argc>1?stoi(argv[1]):8;
    if(top<2||top>8)return 2;
    cout<<setprecision(17)<<"k,n,j,vacuum,common_over_n\n";
    for(int k=2;k<=top;k+=2){
        Basis basis(2*k,0);
        for(double n:{0.,.5,1.,1.5,2.})profiles(k,n,basis);
        cerr<<"completed positive size "<<k<<endl;
    }
}
