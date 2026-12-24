// Exhaust graph lifts for a rectangle of one list and up to two partners.
// Input after cosines is id, action, sizes, two half-open intervals,
// X, A, B, number of targets, and the Y's.
#include "graph_phase.hpp"

// Solve the 19 linear and 19 quadratic equations from graph_phase.hpp.
// All arithmetic on slots is in F_3.  The 729 assignments on the last
// six coordinates are tested together, first against eight quadratics.
constexpr int F6=6,N6=729;
using TableMask=array<U,12>;
struct Slice {
    U v=0,q=0,slope[32]{};
};
struct Speed {
    Domain d;
    Affine m;
    Poly p;
    int cut=0;
    U spread[32]{};
    vector<Slice> parts[3],lead;
    vector<TableMask> layer[8];
    U finalvars[N6]{},qend[N6]{};
    int digit[N6][F6]{};
    Slice build(U v,int a,int b,bool lin){
        Slice w;
        w.v=v;
        // eval(...,true) includes the constant. We add that just once.
        w.q=p.eval(v,a,b,lin);
        if(lin)w.q=sub(w.q,p.constant);
        for(int i=a;i<b;i++)for(int k=b;k<m.n;k++)
            w.slope[k]=add(w.slope[k],term(p.q[i][k],get(v,i)));
        return w;
    }
    void prepare(const A& b,const X& y){
        d.init(b,y);m.init(d);p.init(d,m);
        need(m.rank==19&&m.n>=25&&m.n<=32);
        cut=m.n-F6;
        for(int j=0;j<32;j++)for(int k=0;k<5;k++)
            spread[j]|=U((j>>k)&1)<<(12*k);
        for(int k=0;k<3;k++){
            int a=6*k,b0=k==2?19:6*(k+1);
            for(int i=0;i<ipow(b0-a);i++)parts[k].push_back(build(digits(i,a),a,b0,true));
        }
        for(int i=0;i<ipow(cut-19);i++)lead.push_back(build(digits(i,19),19,cut,false));
        for(auto& l:layer)l.resize(3*N6);
        U simple[N6];
        for(int i=0;i<N6;i++){
            simple[i]=digits(i,0);
            for(int j=0;j<F6;j++)digit[i][j]=get(simple[i],j);
            finalvars[i]=digits(i,cut);
            qend[i]=p.eval(finalvars[i],cut,m.n,false);
        }
        for(int i=0;i<N6;i++)for(int slope=0;slope<N6;slope++){
            int z=dot(simple[i],simple[slope]);
            for(int j=0;j<8;j++){
                int b0=mod(-get(qend[i],j)-z);
                layer[j][3*slope+b0][i/64]|=U(1)<<(i%64);
            }
        }
    }
    U lanes(U z)const{return spread[z&31]+2*spread[(z>>32)&31];}
    // Four base-three integers, seven digits each, in twelve-bit lanes.
    U addresses(U q,const U* w,int offset)const{
        U h=0;
        for(int i=F6-1;i>=0;i--)h=3*h+lanes(w[i]>>offset);
        return 3*h+lanes(q>>offset);
    }
    template<class Fn> void solve(FQ target,Fn fn)const{
        U v;
        need(m.solve(target.f,v));
        int key[3]={};
        for(int i=18;i>=0;i--){int k=min(2,i/6);key[k]=3*key[k]+get(v,i);}
        auto& a=parts[0][key[0]];auto& b=parts[1][key[1]];auto& c=parts[2][key[2]];
        U r=add(sub(p.constant,target.q),add(c.q,add(a.q,b.q)));
        for(int i=6;i<12;i++)r=add(r,term(a.slope[i],get(v,i)));
        for(int i=12;i<19;i++)r=add(r,term(add(a.slope[i],b.slope[i]),get(v,i)));
        U w[32];
        for(int j=19;j<m.n;j++)w[j]=add(add(p.lin[j],a.slope[j]),add(b.slope[j],c.slope[j]));
        for(const Slice& t:lead){
            U h=add(r,t.q);
            for(int j=19;j<cut;j++)h=add(h,term(w[j],get(t.v,j)));
            U g[F6];
            for(int j=0;j<F6;j++)g[j]=add(w[cut+j],t.slope[cut+j]);
            U ax=addresses(h,g,0),ay=addresses(h,g,4);
            const TableMask* cell[8];
            for(int j=0;j<4;j++){
                cell[j]=&layer[j][ax&4095];ax>>=12;
                cell[j+4]=&layer[j+4][ay&4095];ay>>=12;
            }
            TableMask keep;
            for(int k=0;k<12;k++){
                U e=~U(0);
                for(int j=0;j<8;j++)e&=(*cell[j])[k];
                keep[k]=e;
            }
            for(int k=0;k<12;k++)for(U z=keep[k];z;z&=z-1){
                int i=k*64+__builtin_ctzll(z);
                U q=add(h,qend[i]);
                for(int j=0;j<F6;j++)q=add(q,term(g[j],digit[i][j]));
                if(!q)fn(m.restore(v|t.v|finalvars[i]));
            }
        }
    }
    void planted()const{
        U seed=273;
        for(int j=0;j<12;j++){
            U v=0;bool found=false;
            for(int i=0;i<m.n;i++){
                seed=seed*6364136223846793005ULL+1;
                v|=sx(i,(seed>>32)%3);
            }
            auto rhs=d.value(v);
            solve(rhs,[&](U z){found|=(z==v);});
            need(found);
        }
    }
};

// At t=0 the required row sums prune the recursion. The moving rows
// use a full product, fixing one phase only on the first side at t=1.
struct Column {
    Block block{};
    Triple row{};
};
static void combine(Block& a,const Block& b){
    joinMask(a.neg,b.neg);
    for(int i=0;i<12;i++)for(int j=0;j<3;j++)a.f[i][j]+=b.f[i][j];
}
struct List {
    vector<Column> options[12];
    vector<Block> keep;
    int t=0,lo=0,hi=0,written=0;
    static void site(Block& b,int i,int v){
        if(v<0)set1(b.neg,i);
        for(int h=0;h<12;h++)for(int k=0;k<3;k++)
            b.f[h][k]+=v*cs[((37+9*rep[h])*i+111*k)%333];
    }
    void visit(int h,Triple needrows,Block a){
        if(h==12){
            if(written>=lo&&written<hi)keep.push_back(a);
            written++;
            return;
        }
        for(const auto& e:options[h]){
            auto left=needrows;bool fail=false;
            for(int i=0;i<3;i++){left[i]-=e.row[i];if(abs(left[i])>11-h)fail=true;}
            if(fail)continue;
            auto b=a;combine(b,e.block);
            visit(h+1,left,b);
        }
    }
    void generate(const A& p,const X& x,int s,int start,int stop,int count){
        t=s;lo=start;hi=stop;
        need(0<=lo&&lo<hi&&hi<=count);
        Block center{};Triple req{};
        for(int k=0;k<3;k++){
            int r=t+3*k,u=t?p[crt(t,0)%111]/3:sig(x[r]);
            need(abs(u)==1);
            site(center,crt(r,0),u);
            if(!t){need((x[r]-u)%3==0);req[k]=(x[r]-u)/3;}
        }
        bool fixed=false;
        for(int h=0;h<12;h++){
            int j=rep[h],z=p[crt(t,j)%111];
            for(int a:{-1,1})for(int b:{-1,1})for(int c:{-1,1}){
                if(a+b+c!=z)continue;
                if(t==1&&!fixed&&abs(z)==1&&a!=-z)continue;
                Column col;Triple signs{a,b,c};
                if(!t)col.row=signs;
                for(int v=0,w=j;v<3;v++,w=w*10%37)
                    for(int k=0;k<3;k++){
                        int r=t+3*((k+v*t*graph)%3),i=crt(r,w);
                        need(p[i%111]==z);
                        site(col.block,i,signs[k]);
                    }
                options[h].push_back(col);
            }
            if(abs(z)==1)fixed=true;
        }
        need(t!=1||fixed);
        if(!t){visit(0,req,center);need(written==count);}
        else{
            int total=1;for(auto& v:options)total*=int(v.size());
            need(total==count);
            for(int j=lo;j<hi;j++){
                int v=j;
                Block b=center;
                for(int h=11;h>=0;h--){
                    int d=int(options[h].size());
                    combine(b,options[h][v%d].block);
                    v/=d;
                }
                keep.push_back(b);
            }
        }
        need(int(keep.size())==hi-lo);
    }
};
static U encode_phase(const Mask& a,const A& p){
    U z=0;
    for(int t=0;t<3;t++)for(int h=0;h<12;h++){
        int y=p[crt(t,rep[h])%111];if(abs(y)==3)continue;
        int j=-1;
        for(int k=0;k<3;k++)if(sign(a,crt(t+3*k,rep[h]))==-y){need(j==-1);j=k;}
        need(j!=-1);
        z=3*z+j;
    }
    return z;
}

struct Search {
    Speed sol;
    Grid g[12];
    A a0,b0;
    X x;
    vector<X> ys;
    vector<FQ> rhs;
    U visits=0,retained=0,fp=0,squares=0,matched=0,exact=0;
    bool test=false;
    void report(const Mask& a,FQ target,U phase){
        const auto& d=sol.d;
        FQ value=d.value(phase);
        need(value.f==target.f&&value.q==target.q);
        matched++;
        auto b=d.sign(phase);
        X sums{};for(int i=0;i<333;i++)sums[i%9]+=sign(b,i);
        verify(a,a0,x);verify(b,b0,sums);
        int lag=-1,error=0;
        if(find(ys.begin(),ys.end(),sums)!=ys.end()){
            exact++;
            lag=0;
            auto p=doubled(a),q=doubled(b);
            for(int i=1;i<=332;i++){
                int h=countat(p,i)+countat(q,i);
                if(h!=165){lag=i;error=4*h-662;break;}
            }
        }
        cout<<"point "<<encode_phase(a,a0)<<" "<<encode_phase(b,b0)<<" "<<lag<<" "<<error<<"\n";
        if(!lag){
            cout<<"solution\n";
            for(const auto& z:{a,b}){for(int i=0;i<333;i++)cout<<(get1(z,i)?'-':'+');cout<<endl;}
            exit(0);
        }
    }
    void keep(const Block& p,const Block& q,const Block& r){
        Mask a=p.neg;
        joinMask(a,q.neg);joinMask(a,r.neg);
        if((retained&(retained-1))==0)verify(a,a0,x);
        retained++;
        U stamp=0;for(U u:a)stamp=100003*stamp+u;
        fp+=stamp;squares+=stamp*stamp;
        auto w=power(a,true);
        for(FQ side:rhs){
            FQ target{w.f|side.f,w.q|side.q};
            U old=matched;
            sol.solve(target,[&](U z){report(a,target,z);});
            if(retained==1||test){
                U v;need(sol.m.solve(target.f,v));
                U n=0;
                for(int i=0;i<ipow(sol.m.n-19);i++){
                    U e=v|digits(i,19);
                    if(sol.p.eval(e,0,sol.m.n,true)==target.q)n++;
                }
                need(n+old==matched);
            }
        }
    }
    void run(int task){
        Triple sizes,perm{0,1,2};
        for(int& h:sizes)need(bool(cin>>h)&&h>0);
        int left,right,lo,hi;
        need(bool(cin>>left>>right>>lo>>hi));
        for(int& h:x)need(bool(cin>>h));
        for(int& h:a0)need(bool(cin>>h));
        for(int& h:b0)need(bool(cin>>h));
        int ny;
        need(bool(cin>>ny)&&ny>0&&ny<=2);
        ys.resize(ny);
        for(auto& y:ys){
            for(int& h:y)need(bool(cin>>h));
            need(sig(y[0])==-1&&sig(y[3])==1&&sig(y[6])==1);
            auto u=targets(y);
            if(rhs.empty()||u.f!=rhs[0].f||u.q!=rhs[0].q)rhs.push_back(u);
        }
        sol.prepare(b0,ys.front());sol.planted();
        sort(perm.begin(),perm.end(),[&](int i,int j){
            return make_pair(sizes[i],i)<make_pair(sizes[j],j);
        });
        List z[3];
        for(int i=0;i<3;i++){
            int n=sizes[perm[i]];
            z[i].generate(a0,x,perm[i],i==0?left:i==2?lo:0,i==0?right:i==2?hi:n,n);
        }
        auto& a=z[0].keep;auto& b=z[1].keep;auto& c=z[2].keep;
        int na=int(a.size()),nb=int(b.size()),nc=int(c.size());
        if(!direct)for(int f=0;f<12;f++)g[f].init(c,f);
        int d=(perm[0]+3-perm[2])%3;
        require(d==1 || d==2);
        for(int i=0;i<na;++i)for(int j=0;j<nb;++j){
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
                    if(ok)keep(a[i],b[j],c[k]);
                }
            }
        }

        cout<<"graph "<<task<<" "<<graph<<" "<<sol.m.n<<" "<<rhs.size()<<" "<<visits
            <<" "<<retained<<" "<<fp<<" "<<squares<<" "<<matched<<" "<<exact<<endl;
    }
};
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    direct=argc>1&&atoi(argv[1])==1;
    int cut,task;need(bool(cin>>cut)&&cut==25846028);
    for(int& v:cs)need(bool(cin>>v)&&abs(v)<=1000000);
    while(cin>>task){
        auto tm=clock();
        need(bool(cin>>graph)&&(graph==1||graph==2));
        auto job=make_unique<Search>();
        job->test=argc>2&&atoi(argv[2])==1;
        job->run(task);
        cerr<<task<<" "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
