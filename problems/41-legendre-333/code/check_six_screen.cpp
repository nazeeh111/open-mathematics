// Check the sign screen independently by intersecting half planes.
// Input is the cosine table followed by indices and two projections.
#include "audit_six.hpp"
using Z=int64_t;
static bool reflect=true;
static constexpr int R=25846362,scale=500000;
static int cs[333],at[9][37];
static int binof(int x){return x<0?-((-x+scale-1)/scale):x/scale;}
struct Plane{
    int bottom,top,width;
    vector<U> table;
    const U* cap(int h)const{
        int a=min(top,binof(h));
        return a<bottom?nullptr:&table[(a-bottom)*width];
    }
    void init(const vector<int>& data){
        int n=int(data.size());
        width=(n+63)/64;
        bottom=binof(*min_element(data.begin(),data.end()));
        top=binof(*max_element(data.begin(),data.end()));
        table.resize((top+1-bottom)*width);
        for(int j=0;j<n;j++){
            int k=binof(data[j])-bottom;
            table[k*width+j/64]|=U(1)<<(j%64);
        }
        for(int j=width;j<int(table.size());j++)table[j]|=table[j-width];
    }
};
struct Freq{int x,y;};
using Forms=array<Freq,36>;
static void transform(const vector<Bits>& blocks,int t,int tail,vector<Forms>& z){
    z.resize(blocks.size());
    // The direct character (1+3l, 2^h) is rotated by -l times the
    // tail index in units of 120 degrees. On the tail l is irrelevant.
    for(int h=0,f=1;h<12;h++,f=f*2%37)for(int l=0;l<(t==tail?1:3);l++){
        int x[333]{},y[333]{};
        for(int i=t;i<333;i+=3){
            int a=((37+9*f+111*l)*i+111*l*(3-tail))%333;
            x[i]=cs[a];y[i]=cs[(a+111)%333];
        }
        for(size_t j=0;j<z.size();j++){
            int a=0,b=0;
            for(int i=t;i<333;i+=3){
                int s=blocks[j][i]?-1:1;
                a+=s*x[i];b+=s*y[i];
            }
            z[j][12*l+h]={a,b};
        }
    }
}
static bool lead(const Bits& w,int t){
    for(int i=t;i<9;i+=3)for(int j=1;j<=18;j++){
        bool a=w[at[i][j]],b=w[at[i][37-j]];
        if(a!=b)return a;
    }
    return true;
}
struct Job{
    int id;
    X x;P data;
    Initial init;
    U visits=0,kept=0;
    int order[3]={0,1,2};
    vector<Forms> d[3];
    Plane axis[12][6];
    void preparePlanes(){
        for(int h=0;h<12;h++){
            vector<int> w[6];
            for(auto& z:d[2]){
                auto [a,b]=z[h];
                int j=0;
                for(int t:{a,-a,b,-b,a+b,-a-b})w[j++].push_back(t);
            }
            for(int i=0;i<6;i++)axis[h][i].init(w[i]);
        }
    }
    void pair(int i,int j){
        int n=int(d[2].size());
        visits+=n;
        Forms g;
        int hi=0,ht=-1000000000;
        const U* pointers[72];int m=0;
        for(int h=0;h<12;h++){
            int a[3],b[3],c[3];
            for(int q=0;q<3;q++){
                int z=12*q+h;
                a[q]=d[0][i][z].x+d[1][j][z].x;
                b[q]=d[0][i][z].y+d[1][j][z].y;
                c[q]=a[q]+b[q];g[z]={a[q],b[q]};
            }
            int k=0;
            for(auto w:{a,b,c}){
                int lo=min({w[0],w[1],w[2]}),up=max({w[0],w[1],w[2]});
                for(int v:{up,-lo}){
                    auto& p=axis[h][k++];
                    if(R-v>=p.top*scale)continue;
                    const U* z=p.cap(R-v);
                    if(!z)return;
                    if(v>ht){ht=v;hi=m;}
                    pointers[m++]=z;
                }
            }
        }
        if(m)swap(pointers[0],pointers[hi]);
        for(int h=0;64*h<n;h++){
            U w=m?pointers[0][h]:~U(0);
            for(int l=1;l<m&&w;l++)w&=pointers[l][h];
            if(!m&&n-64*h<64)w&=(U(1)<<(n-64*h))-1;
            while(w){
                int k=h*64+__builtin_ctzll(w);w&=w-1;
                need(k<n);
                bool good=true;
                for(int t=0;t<36;t++){
                    int f=t%12;
                    Z u=g[t].x+d[2][k][f].x,v=g[t].y+d[2][k][f].y;
                    if(3*u*u+(u+2*v)*(u+2*v)>3*Z(R)*R){good=false;break;}
                }
                if(good){
                    I v{};
                    v[order[0]]=i;v[order[1]]=j;v[order[2]]=k;
                    if((kept&(kept-1))==0)check(init.get(v),data,x);
                    cout<<v[0]<<" "<<v[1]<<" "<<v[2]<<"\n";kept++;
                }
            }
        }
    }
    void run(){
        init.init(data,x);
        auto& b=init.group;
        sort(order,order+3,[&](int i,int j){
            return b[i].size()==b[j].size()?i<j:b[i].size()<b[j].size();
        });
        cout<<"trial "<<id<<"\nblocks 0";
        for(int t=0;t<3;t++){
            cout<<" "<<b[t].size();need(!b[t].empty());
            transform(b[order[t]],order[t],order[2],d[t]);
        }
        cout<<"\n";
        preparePlanes();
        for(int i=0;i<int(d[0].size());i++)if(!reflect||lead(b[order[0]][i],order[0]))
            for(int j=0;j<int(d[1].size());j++)pair(i,j);
        cout<<"visit 0 "<<visits<<" retained "<<kept<<endl;
    }
};
int main(int argc,char** argv){
    reflect=argc<2||atoi(argv[1])==0;
    ios::sync_with_stdio(false);cin.tie(nullptr);
    prepare();
    for(int i=0;i<333;i++)at[i%9][i%37]=i;
    int v,id;need(bool(cin>>v)&&v==25846028);
    for(auto& i:cs)need(bool(cin>>i)&&abs(i)<=1000000);
    while(cin>>id){
        auto t=clock();
        Job w;w.id=id;
        for(auto& x:w.x)need(bool(cin>>x));
        for(auto& x:w.data)need(bool(cin>>x));
        w.run();
        cerr<<id<<" "<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
    need(cin.eof());
}
