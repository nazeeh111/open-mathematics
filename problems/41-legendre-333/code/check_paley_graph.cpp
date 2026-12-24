// Independent graph lift search with half planes and symbolic equations.
// A phase is read from the signs at j=2^h in the twelve noncentral orbits.
#include "check_graph_phase.hpp"
static U phases(const P& p,const Bits& a){
    U z=0;
    for(int t=0;t<3;t++)for(int h=0,j=1;h<12;h++,j=j*2%37){
        int k=-1;
        for(int i=j;i<333;i+=37)if(i%3==t&&abs(p[i%111])==1){
            if(a[i]==(p[i%111]>0)){need(k<0);k=(i%9)/3;}
        }
        if(k>=0)z=3*z+k;
    }
    return z;
}
struct Job{
    int id;
    P other;Engine engine;
    vector<X> all_y,tests;
    U matched=0,exact=0;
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
                    partners(a);
                    kept++;
                }
            }
        }
    }

    void partners(const Bits& a){
        Right r;r.measured(a,false);
        for(auto& y:tests){
            Right t=r;t.margin(y);
            engine.solve(t,[&](const V& v){
                matched++;
                Bits b=engine.f.word(v);
                X margin=short_word(b);
                check(a,data,x);check(b,other,margin);
                Right q;q.measured(b,true);q.margin(margin);
                for(int j=0;j<m;j++)need(mod(t.z[j]-q.z[j])==0);
                need(t.negated==q.negated);
                int lag=-1,val=0;
                if(find(all_y.begin(),all_y.end(),margin)!=all_y.end()){
                    exact++;lag=0;
                    for(int s=1;s<333;s++){
                        int h=sum(a,s)+sum(b,s);
                        if(h!=-2){lag=s;val=h;break;}
                    }
                }
                cout<<"point "<<phases(data,a)<<" "<<phases(other,b)<<" "<<lag<<" "<<val<<"\n";
                if(!lag){
                    cout<<"solution\n";
                    for(auto& z:{a,b}){for(int i=0;i<333;i++)cout<<(z[i]?'-':'+');cout<<endl;}
                    exit(0);
                }
            });
        }
    }
    void run(){
        I sizes;
        for(int& h:sizes)need(bool(cin>>h)&&h>0);
        int l,r,lo,hi;need(bool(cin>>l>>r>>lo>>hi));
        for(int& h:x)need(bool(cin>>h));
        for(int& h:data)need(bool(cin>>h));
        for(int& h:other)need(bool(cin>>h));
        int n;need(bool(cin>>n)&&1<=n&&n<=2);
        all_y.resize(n);
        for(auto& y:all_y){
            for(int& h:y)need(bool(cin>>h));
            need(centre(y[0])==-1&&centre(y[3])==1&&centre(y[6])==1);
            if(tests.empty()||mod((y[3]-tests[0][3])/6)||mod((y[6]-tests[0][6])/6))tests.push_back(y);
        }
        init.init(data,x);
        auto& b=init.group;
        for(int i=0;i<3;i++)need(int(b[i].size())==sizes[i]);
        sort(order,order+3,[&](int i,int j){
            return b[i].size()==b[j].size()?i<j:b[i].size()<b[j].size();
        });
        need(l>=0&&l<r&&r<=sizes[order[0]]);
        need(lo>=0&&lo<hi&&hi<=sizes[order[2]]);
        for(int i=0;i<3;i++){
            auto& q=b[order[i]];
            if(i==0)q=vector<Bits>(q.begin()+l,q.begin()+r);
            if(i==2)q=vector<Bits>(q.begin()+lo,q.begin()+hi);
            transform(q,order[i],order[2],d[i]);
        }
        preparePlanes();
        engine.init(other,tests[0]);engine.planted();
        for(int i=0;i<r-l;i++)for(int j=0;j<int(d[1].size());j++)pair(i,j);
        cout<<"graph "<<id<<" "<<action<<" "<<engine.f.n<<" "<<tests.size()<<" "<<visits
            <<" "<<kept<<" "<<fp<<" "<<squares<<" "<<matched<<" "<<exact<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);startup();
    int cut,id;
    need(bool(cin>>cut)&&cut==25846028);
    for(int& c:cs)need(bool(cin>>c)&&abs(c)<=1000000);
    while(cin>>id){
        clock_t t=clock();
        need(bool(cin>>action)&&(action==1||action==2));
        Job w{};w.id=id;w.run();
        cerr<<id<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
