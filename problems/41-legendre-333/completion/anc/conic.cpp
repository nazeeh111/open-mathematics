#include "binary.hpp"
// Lifting and all integer comparisons for three compatible completions.
Pair row_at(Pair q,int s){return {R(q.x,s)^R(q.x,n-s),R(q.y,s)^R(q.y,n-s)};}
struct Fixed{
    vector<Pair> eqs;
    vector<U> ways;
    vector<int> pivots;
    vector<Pair> kernel;
    vector<U> checks;
    array<array<U,512>,10> table;
    U unmap(Pair q)const{
        U r=0;
        for(int j=0;j<5;j++)r^=table[j][(q.x>>(9*j))&511]^table[j+5][(q.y>>(9*j))&511];
        return r;
    }
    void init(const Projection& proj) {
        int rows=int(proj.eqs.size());
        need(rows<64);
        for(int j=0;j<rows;j++){
            Pair v;
            for(int i=0;i<m;i++)if(proj.eqs[j][i]%2)v.flip(i);
            eqs.push_back(v);
            ways.push_back(bit(j));
        }
        vector<int> free;
        int r=0;
        for(int i=0;i<m;i++){
            int p=r;while(p<rows&&!eqs[p].get(i))++p;
            if(p==rows){free.push_back(i);continue;}
            swap(eqs[p],eqs[r]);swap(ways[p],ways[r]);
            for(int j=0;j<rows;j++)if(j!=r&&eqs[j].get(i)){
                eqs[j]=eqs[j]^eqs[r];ways[j]^=ways[r];
            }
            pivots.push_back(i);++r;
        }
        for(int j=r;j<rows;j++){need(!eqs[j].weight());checks.push_back(ways[j]);}
        for(int i:free){
            Pair x;x.flip(i);
            for(int j=0;j<r;j++)if(eqs[j].get(i))x.flip(pivots[j]);
            kernel.push_back(x);
        }
        need(kernel.size()<=38);
        for(int k=0;k<10;k++)for(int i=0;i<512;i++){
            U v=0;
            for(size_t j=0;j<kernel.size();j++){
                U w=k<5?kernel[j].x:kernel[j].y;
                if(__builtin_parityll((w>>(9*(k%5)))&i))v|=bit(j);
            }
            table[k][i]=v;
        }
    }
    U equations(const Order& o,Pair p)const{
        U key=0;
        int k=o.fixed.weight();
        auto sum=[&](U w,U z,int e){
            int r=(315+e)/2-(4*(37-wt(z))+wt(w));
            need(r%2==0);
            if((r/2)%2)key|=bit(k);
            k++;
        };
        sum(p.x,o.fixed.x,o.e);
        sum(p.y,o.fixed.y,o.h);
        Pair v1= {R(p.x,n-o.a[1]),R(p.y,n-o.b[1])};
        Pair v2= {R(p.x,n-o.a[2]),R(p.y,n-o.b[2])};
        for(Pair v:{v1,v2})for(int d=1;d<=18;d++){
            U mask=bit(d)|bit(n-d);
            int val=wt(p.x&mask)+wt(p.y&mask)-wt(v.x&mask)-wt(v.y&mask);
            need(val%2==0);
            if((val/2)%2)key|=bit(k);
            k++;
        }
        need(k==int(eqs.size()));
        return key;
    }
    bool particular(U key,Pair& u)const{
        for(U h:checks)if(__builtin_parityll(h&key))return false;
        u={};
        for(size_t i=0;i<pivots.size();i++)if(__builtin_parityll(key&ways[i]))u.flip(pivots[i]);
        return true;
    }
    // Binary tangent equations on the remaining variables.
    bool tangent(const Order& o,Pair p,Pair& start,vector<Pair>& code)const{
        int k=int(kernel.size());
        U a[19];int col[19];
        const int target=1494+9*(o.e+o.h)/2;
        Pair q=p^Pair{1,1};
        auto enter=[&](int i,Pair row,int b){
            int rhs=(b&1)^row.parity(start);
            a[i]=unmap(row)|(U(rhs)<<k);
        };
        int d=target+167-q.weight();
        if(d%4)return false;
        enter(0,q^Pair{all,all},d/4);
        for(int i=1;i<=18;i++){
            int rhs=target-wt(q.x&R(q.x,i))-wt(q.y&R(q.y,i));
            need(rhs%2==0);
            enter(i,row_at(q,i),rhs/2);
        }
        int r=0;U mask=bit(k)-1;
        while(r<19){
            int t=r;while(t<19&&!(mask&a[t]))t++;
            if(t==19)break;
            swap(a[r],a[t]);
            const int j=__builtin_ctzll(a[r]&mask);
            col[r]=j;mask^=bit(j);
            for(int i=0;i<19;++i)
                if(i!=r)a[i]^=a[r]*((a[i]>>j)&1);
            ++r;
        }
        for(int i=r;i<19;i++){need(!(a[i]&(bit(k)-1)));if(a[i])return false;}
        for(int i=0;i<r;i++)if(a[i]&bit(k))start=start^kernel[col[i]];
        code.clear();
        while(mask){
            int j=__builtin_ctzll(mask);mask&=mask-1;
            Pair v=kernel[j];
            for(int i=0;i<r;i++)if(a[i]&bit(j))v=v^kernel[col[i]];
            code.push_back(v);
        }
        return true;
    }
};
struct Statistics{
    U conic=0,parity=0,dual=0,fixed=0,space=0,total=0,low=0,near=0,visits=0,tested=0,solutions=0;
    U dims[40]={},hist[24]={};
};
struct Search{
    Order o;
    Projection pr;
    Fixed f;
    Statistics s;
    vector<Pair> code;
    void check(Pair p,Pair k){
        Vec z={};
        for(int i=0;i<m;i++){
            int a=o.fixed.get(i)?-9:(2*int(p.get(i))-1)*(k.get(i)?-3:1);
            need((a+9)/2%4==int(p.get(i))+2*int(k.get(i)));
            z[i]=a;
        }
        for(auto& row:pr.eqs){
            int d=inner_product(z.begin(),z.end(),row.begin(),0)-row[m];
            need(d%8==0);
        }
        for(int i=0;i<3;i++){
            z[o.a[i]]+=18;z[37+o.b[i]]+=18;
            for(int d=0;d<=18;d++){
                int c=0;
                for(int j=0;j<37;j++)c+=z[j]*z[(j+d)%37]+z[37+j]*z[37+(j+d)%37];
                int change=o.e+o.h-accumulate(z.begin(),z.end(),0);
                need((c+18-668*(d==0)-18*change)%(d?16:32)==0);
            }
            z[o.a[i]]-=18;z[37+o.b[i]]-=18;
        }
    }
    void trial(Pair p,Pair k,int low){
        ++s.low;++s.hist[low];
        if(s.low<3)check(p,k);
        // Minimal representatives, with room for steps of eight.
        if((o.extras-low)%2)return;
        int room=(o.extras-low)/2;
        int debt=0;
        for(int i=0;i<=1;i++){
            int target=(i?o.h:o.e)-18;
            U v=i?p.y:p.x,u=i?k.y:k.x,z=i?o.fixed.y:o.fixed.x;
            int sum=2*wt(v)-37-8*wt(z)+4*wt(u)-8*wt(u&v);
            int diff=target-sum; need(diff%8==0);
            debt+=abs(diff/8);
        }
        if(debt>room||(room-debt)%2)return;
        ++s.near;
        complete(p,k,room);
    }
    // The remaining possibilities at a position are exactly steps of eight.
    Vec z;
    struct Condition{int len=0;int j[8],a[8];};
    array<Condition,36> cond;
    void prepare(){
        for(int i=0;i<36;i++){
            auto& u=cond[i];
            auto& r=pr.eqs[pr.eqs.size()-36+i];
            for(int j=0;j<m;j++)if(r[j]){
                need(u.len<8);
                u.j[u.len]=j;u.a[u.len]=r[j];u.len++;
            }
        }
    }
    void verify(){
        ++s.tested;
        int bad=0;
        for(int r=0;r<3;r++){
            z[o.a[r]]+=18;
            z[n+o.b[r]]+=18;
            for(int i:z)need(i%2!=0&&abs(i)<=9);
            need(accumulate(z.begin(),z.begin()+n,0)==o.e);
            need(accumulate(z.begin()+n,z.end(),0)==o.h);
            for(int d=0;d<=18;d++){
                int c=0;
                for(int j=0;j<n;j++)c+=z[j]*z[(j+d)%n]+z[n+j]*z[n+(j+d)%n];
                if(!d)need(c==650);
                if(c!=668*(d==0)-18)bad++;
            }
            z[o.a[r]]-=18;
            z[n+o.b[r]]-=18;
        }
        if(!bad){
            ++s.solutions;
            cout<<"three "<<o.e<<" "<<o.h<<" "<<o.a[2]<<" "<<o.b[1]<<" "<<o.b[2];
            for(int x:z)cout<<" "<<x;
            cout<<endl;
        }
    }
    // Rows with nonzero debt must contain at least one further change.
    void fill(int room,Pair locked,int sx,int sy) {
        ++s.visits;
        int debt=abs(sx)+abs(sy);
        if(debt>room||((room-debt)&1))return;
        int high=0,idx=-1,total=0;
        for(int k=0;k<36;k++){
            int v=0;
            const auto& c=cond[k];
            for(int u=0;u<c.len;u++)v+=c.a[u]*z[c.j[u]];
            need(v%8==0);
            if(!v)continue;
            int a=abs(v)/8;
            total+=a;
            if(total>4*room)return;
            if(a>high)high=a,idx=k;
        }
        if(!room){need(!debt&&idx<0);verify();return;}
        auto take=[&](int j){
            if(locked.get(j))return;
            locked.flip(j);
            int old=z[j];
            need(abs(old)==1||abs(old)==3);
            for(int u:{-1,1}){
                int w=old+8*u;
                if(abs(w)>9)continue;
                int cost=(w*w-old*old)/16;
                need(cost==1||cost==3||cost==5);
                if(cost>room)continue;
                z[j]=w;
                fill(room-cost,locked,sx-u*(j<n),sy-u*(j>=n));
                z[j]=old;
            }
        };
        if(idx>=0){
            const auto& c=cond[idx];
            for(int u=0;u<c.len;u++)take(c.j[u]);
        }else{
            int l=sy&&!sx?n:0,r=sx? n:m;
            for(int j=l;j<r;j++)take(j);
        }
    }
    void complete(Pair p,Pair k,int room){
        int x=o.e-18,y=o.h-18;
        for(int j=0;j<n;j++){
            U b=bit(j);
            z[j]=(o.fixed.x&b)?-9:((p.x&b)?1:-1)*((k.x&b)?-3:1);
            z[n+j]=(o.fixed.y&b)?-9:((p.y&b)?1:-1)*((k.y&b)?-3:1);
            x-=z[j];y-=z[n+j];
        }
        need(!(x%8)&&!(y%8));
        fill(room,o.fixed,x/8,y/8);
    }
    void process(Pair p) {
        ++s.conic;
        if(!o.allowed(p))return;
        ++s.parity;
        if(!pr.allowed(p))return;
        ++s.dual;
        if(s.dual<3)need(o.binary(p));
        U key=f.equations(o,p);
        Pair start;
        if(!f.particular(key,start))return;
        ++s.fixed;
        if(!f.tangent(o,p,start,code))return;
        ++s.space; ++s.dims[code.size()];
        U limit=bit(int(code.size()));
        s.total+=limit;
        if(s.space<2){check(p,start);for(auto w:code)check(p,w^start);}
        Pair v=start;
        for(U i=0;i<limit;){
            int h=v.weight();
            if(h<=o.extras)trial(p,v,h);
            if(++i==limit)break;
            v=v^code[__builtin_ctzll(i)];
        }
    }
    void ready(){
        pr.init(o);
        if(pr.base<=0){ prepare();f.init(pr);code.reserve(40); }
    }
    void show()const{
        cout<<o.e<<" "<<o.h<<" "<<o.a[2]<<" "<<o.b[1]<<" "<<o.b[2]<<" "<<pr.base;
        cout<<" "<<s.conic<<" "<<s.parity<<" "<<s.dual<<" "<<s.fixed<<" "<<s.space<<" "<<s.total<<" "<<s.low<<" "<<s.near<<" "<<s.visits<<" "<<s.tested<<" "<<s.solutions;
        for(int j=0;j<40;j++)if(s.dims[j])cout<<" D"<<j<<"="<<s.dims[j];
        for(int j=0;j<24;j++)if(s.hist[j])cout<<" H"<<j<<"="<<s.hist[j];
        cout<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Field::setup();
    int j,s,t,bits;U count=0;
    while(cin>>j>>s>>t>>bits){
        need(j>=2&&j<37&&s>=1&&s<37&&t>=1&&t<37&&t!=s&&bits>0&&bits<16);
        Search cases[4];Pair adj[4];
        bool run=false;
        for(int i=0;i<4;i++)if(bits&bit(i)){
            auto& g=cases[i];
            g.o.set(i&1?-1:1,i&2?-1:1,j,s,t);
            g.ready(); adj[i]=g.o.adjust();
            need(bool(adj[i].x)==bool(i&1)&&bool(adj[i].y)==bool(i&2));
            if(g.pr.base<=0)run=true;
        }
        if(run){
            Field::Table table({0,1,j},{0,s,t});
            U nsol=0;
            table.each([&](Pair x){
                ++nsol;
                int i=(x.x&1)|((x.y&1)<<1);
                if((bits&bit(i))&&cases[i].pr.base<=0)cases[i].process(x^adj[i]);
            });
            if(!nsol){
                // With zero mixed coefficient the left side is additive over F2.
                // Evaluate the linearized equation on an actual polynomial basis.
                need(!table.b);
                int B[18]={},rank=0;
                auto eliminate=[&](int v){
                    for(int k=17;k>=0;k--)if(v>>k&1){
                        if(B[k])v^=B[k];else break;
                    }
                    return v;
                };
                for(int k=0;k<36;k++){
                    Pair z=table.expand_at(k<18?1<<k:0,k<18?0:1<<(k-18));
                    int v=Field::norm(z.x)^Field::norm(z.y)^Field::trace(z.x^z.y);
                    int r=eliminate(v);
                    if(r){B[31-__builtin_clz(unsigned(r))]=r;rank++;}
                }
                need(eliminate(Field::one)!=0);
                cerr<<"no binary point "<<j<<" "<<s<<" "<<t<<" rank "<<rank<<endl;
            }
            for(int i=0;i<4;i++)if((bits&bit(i))&&cases[i].pr.base<=0)cases[i].s.conic=nsol;
        }
        for(int i=0;i<4;i++)if(bits&bit(i))cases[i].show();
        cout<<"end "<<j<<" "<<s<<" "<<t<<" "<<bits<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
        count++;
    }
    cerr<<count<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
