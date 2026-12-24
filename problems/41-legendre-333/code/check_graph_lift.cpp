#include "check_graph_phase.hpp"
struct Job{
    int id,lo,hi;
    X y;P other;Engine engine;
    U fp=0,squares=0;
    static U hash(const Bits& a){
        U q=0;
        for(int d=0;d<6;d++){
            U z=0;
            for(int k=0;k<64&&64*d+k<333;k++)if(a[64*d+k])z|=U(1)<<k;
            q=q*100003+z;
        }
        return q;
    }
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
                    Bits a=init.get(v);
                    if((kept&(kept-1))==0)check(a,data,x);
                    U f=hash(a);fp+=f;squares+=f*f;
                    Right r;r.measured(a,false);engine.run(y,a,r);
                    kept++;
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
        need(0<=lo&&lo<hi&&hi<=int(d[0].size()));
        engine.init(other,y);engine.planted();
        for(int i=lo;i<hi;i++)
            for(int j=0;j<int(d[1].size());j++)pair(i,j);
        need(kept==engine.testedRows);
        cout<<"audit "<<id<<" "<<action<<" "<<lo<<" "<<hi<<" "<<visits<<" "<<kept<<" "<<fp<<" "<<squares<<" "<<engine.matches<<" "<<engine.exact<<" "<<engine.all<<endl;
    }
};

int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    startup();
    int v,id;need(bool(cin>>v)&&v==25846028);
    for(auto& i:cs)need(bool(cin>>i)&&abs(i)<=1000000);
    while(cin>>id){
        auto t=clock();Job w{};w.id=id;
        int interval;need(bool(cin>>action>>w.lo>>w.hi>>interval)&&!interval);
        need(action==1||action==2);
        for(int& x:w.x)need(bool(cin>>x));
        for(int& x:w.data)need(bool(cin>>x));
        for(int& x:w.y)need(bool(cin>>x));
        for(int& x:w.other)need(bool(cin>>x));
        w.run();
        cerr<<id<<" "<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
    need(cin.eof());
}
