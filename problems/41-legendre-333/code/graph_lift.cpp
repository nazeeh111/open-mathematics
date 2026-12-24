#include "graph_phase.hpp"
static int first=0,last=1000000000;
struct Option {Triple val;Mask neg;};
struct Pieces {
    vector<Block> sets[3];
    int nine[9],small[111],t;
    vector<Option> letters[13];
    void emit(const Mask& neg){
        Block a{};
        a.neg=neg;
        for(int i=t;i<333;i+=3){
            int x=sign(neg,i);
            for(int k=0,d=1;k<12;k++,d=d*2%37)
                for(int r=0;r<3;r++)a.f[k][r]+=x*cs[((37+9*d)*i+111*r)%333];
        }
        sets[t].push_back(a);
    }
    void list(int h,Triple sums,Mask x){
        if(h==13){
            require(sums==Triple{});
            emit(x);return;
        }
        for(auto& v:letters[h]){
            Triple u=sums;
            for(int k=0;k<3;k++)u[k]-=v.val[k];
            if(max({abs(u[0]),abs(u[1]),abs(u[2])})>12-h)continue;
            Mask y=x;
            for(int i=0;i<6;i++)y[i]|=v.neg[i];
            list(h+1,u,y);
        }
    }
    void moving(){
        // For t=1,2 every orbit off the center is a 3-cycle
        // on the row indices, so the row sums follow from the margin.
        // At t=1 normalize the first mixed orbit by decimating r.
        bool fixed=false;
        for(int h=0;h<13;h++){
            letters[h].clear();
            int j=h?((1<<(h-1))%37):0;
            int z=small[crt(t,j)%111];
            if(!h)require(abs(z)==3);
            for(int a:{-1,1})for(int b:{-1,1})for(int c:{-1,1}){
                if(a+b+c!=z)continue;
                if(t==1 && !fixed && abs(z)==1 && a!=-z)continue;
                Mask neg{};
                Triple u{a,b,c};
                for(int k=0;k<3;k++)for(int v=0,w=j;v<3;v++,w=w*10%37){
                    int r=t+3*((k+v*graph*t)%3),i=crt(r,w);
                    require(small[i%111]==z);
                    if(u[k]<0)neg[i/64]|=U(1)<<(i%64);
                }
                letters[h].push_back({Triple{},neg});
            }
            if(abs(z)==1)fixed=true;
        }
        if(t==1)require(fixed);
        list(0,Triple{},Mask{});
    }
    void init(){

        for(t=0;t<3;t++){
            if(graph&&t){moving();continue;}
            Triple a{};
            for(int k=0;k<3;k++){
                int v=nine[t+3*k],c=(v-1)%6?-1:1;
                require((v-c)%6==0);
                a[k]=(v-c)/3;
            }
            for(int h=0;h<13;h++){
                letters[h].clear();
                int j=h?((1<<(h-1))%37):0;
                int value=small[crt(t,j)%111];
                for(int u:{-1,1})for(int v:{-1,1})for(int w:{-1,1}){
                    if(u+v+w!=value)continue;
                    Triple signs={u,v,w};
                    Mask neg{};
                    bool ok=true;
                    for(int k=0;k<3;k++){
                        int r=t+3*k;
                        if(!h && (nine[r]-signs[k])%6)ok=false;
                        for(int l:{1,10,26}){
                            int i=crt(r,(j*l)%37);
                            require(small[i%111]==value);
                            if(signs[k]<0)neg[i/64]|=U(1)<<(i%64);
                        }
                    }
                    if(ok)letters[h].push_back({h?signs:Triple{},neg});
                }
            }
            list(0,a,Mask{});
            require(!sets[t].empty());
        }
    }
};
static Pieces rows[2];
static Mask merge(int which,const Triple& ids){
    Mask z{};
    for(int t=0;t<3;t++){
        const Mask& a=rows[which].sets[t][ids[t]].neg;
        for(int i=0;i<6;i++)z[i]|=a[i];
    }
    return z;
}
static void audit(int which,const Mask& a){
    int n[9]={},m[111]={};
    for(int i=0;i<333;i++){
        int v=sign(a,i);
        require(v==sign(a,crt(i*(1+3*graph),i*10)));
        n[i%9]+=v;m[i%111]+=v;
    }
    for(int i=0;i<9;i++)require(n[i]==rows[which].nine[i]);
    for(int i=0;i<111;i++)require(m[i]==rows[which].small[i]);
}

struct Screen {
    Grid g[12];
    int side,perm[3];
    U visits=0,survivors=0;
    Solver* solver;
    X target;
    FQ rhs;
    A input; X actual;
    U fingerprint=0,squares=0;
    void keep(int i,int j,int k){
        ++survivors;
        Triple x{};
        x[perm[0]]=i;x[perm[1]]=j;x[perm[2]]=k;
        auto bits=merge(side,x);
        U z=0;for(auto u:bits)z=z*100003+u;
        fingerprint+=z;squares+=z*z;
        solver->ns=survivors;
        auto p=power(bits,true);
        FQ b{p.f|rhs.f,p.q|rhs.q};
        if((survivors&(survivors-1))==0){verify(bits,input,actual);audit(side,bits);}
        solver->solve(bits,target,b);
    }
    void run(int s){
        side=s;
        auto& z=rows[side].sets;
        for(int t=0;t<3;t++)perm[t]=t;
        sort(perm,perm+3,[&](int a,int b){return make_pair(z[a].size(),a)<make_pair(z[b].size(),b);});
        auto& a=z[perm[0]];auto& b=z[perm[1]];auto& c=z[perm[2]];
        int na=int(a.size()),nb=int(b.size()),nc=int(c.size());
        cout<<"blocks "<<s;for(auto& q:z)cout<<" "<<q.size();cout<<endl;
        if(!direct)for(int f=0;f<12;f++)g[f].init(c,f);
        int d=(perm[0]+3-perm[2])%3;
        require(d==1 || d==2);
        for(int i=first;i<min(na,last);++i)for(int j=0;j<nb;++j){
            visits+=nc;
            const U* cut[36];
            int u[36],v[36],cost[36],order[36];
            bool empty=false;
            int high=0;
            for(int t=0;t<36;t++){
                int f=t/3,m=d*t%3,n=(3-m)%3;
                u[t]=a[i].f[f][m]+b[j].f[f][n];
                v[t]=a[i].f[f][(m+1)%3]+b[j].f[f][(n+1)%3];
                if(!direct){
                    int x=nearest(u[t]),y=nearest(v[t]);
                    cut[t]=g[f].get(x,y);
                    if(!cut[t]){empty=true;break;}
                    cost[t]=x*x+x*y+y*y;
                    if(cost[t]>cost[high])high=t;
                    order[t]=t;
                }
            }
            if(empty)continue;
            if(!direct){
                swap(order[0],order[high]);
                for(int t=1;t<4;t++){
                    int best=t;
                    for(int k=t+1;k<36;k++)if(cost[order[k]]>cost[order[best]])best=k;
                    swap(order[t],order[best]);
                }
            }
            for(int q=0;q<(nc+63)/64;q++){
                U mask=~U(0);
                if(!direct){
                    mask=cut[order[0]][q]&cut[order[1]][q]&cut[order[2]][q]&cut[order[3]][q];
                    for(int t=4;t<36&&mask;++t)mask&=cut[order[t]][q];
                }else if(nc-64*q<64)mask=(U(1)<<(nc-64*q))-1;
                while(mask){
                    int k=64*q+__builtin_ctzll(mask);mask&=mask-1;
                    require(k<nc);
                    bool ok=true;
                    for(int t=0;t<36;t++){
                        int f=t/3;
                        int x=u[t]+c[k].f[f][0],y=v[t]+c[k].f[f][1];
                        if(mag(x,y)>3*I(fine)*fine){ok=false;break;}
                    }
                    if(ok)keep(i,j,k);
                }
            }
        }
        cout<<"visit "<<side<<" "<<visits<<" retained "<<survivors<<endl;
    }
};
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    int mode=argc==2?atoi(argv[1]):0;
    int cut;need(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)need(bool(cin>>x));
    int task;
    while(cin>>task){
        auto start=clock();
        int interval;need(bool(cin>>graph>>first>>last>>interval));
        need(graph==1||graph==2);
        X x{},y{};A a{},b{};
        for(int& k:x)need(bool(cin>>k));
        for(int& k:a)need(bool(cin>>k));
        for(int& k:y)need(bool(cin>>k));
        for(int& k:b)need(bool(cin>>k));
        auto solver=make_unique<Solver>();
        auto& s=*solver;
        s.d.init(b,y);s.m.init(s.d);
        cout<<"rank "<<task<<" "<<s.m.n<<" "<<s.m.rank<<endl;
        if(mode==1)continue;
        solver=make_unique<Solver>();auto& so=*solver;
        so.init(b,y);so.controls();
        rows[0]=Pieces{};
        auto& r=rows[0];
        copy(x.begin(),x.end(),r.nine);
        copy(a.begin(),a.end(),r.small);
        r.init();
        Screen screen{};
        screen.input=a;screen.actual=x;
        screen.solver=solver.get();
        screen.target=y;screen.rhs=targets(y);
        direct=mode==2;
        if(interval>0){
            int c=int(min({r.sets[0].size(),r.sets[1].size(),r.sets[2].size()}));
            first=int(I(first)*c/interval);last=int(I(last)*c/interval);need(last>first);
        }
        screen.run(0);
        cout<<"end "<<task<<" "<<graph<<" "<<first<<" "<<last<<" "<<screen.visits<<" "<<screen.survivors<<" "<<screen.fingerprint<<" "<<screen.squares;
        for(U v:so.stats)cout<<" "<<v;
        cout<<" "<<so.sxsum<<" "<<so.square<<endl;
        cerr<<"cpu "<<task<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
