#include "field37.hpp"

// For the transverse line of case 21, in the frame with first selector
// 7, the two equations specialize to
//     (1+t*t) n + t v = D,     (1+t) n = 1.
// Put b^2=1+t and write the unknown as a norm-one element divided
// by b. Its relative trace before division is b+(D+1)b/(b^2+1).
// The sparse weight is seven. D=1 would force 7 choose 2 even.
struct LiftEntry { int real,imag; };
static LiftEntry trace1[K];
static int map1[K];
struct Linear18{
    int lut[3][64];
    void init(int a){
        for(int h=0;h<3;h++)for(int k=0;k<64;k++)lut[h][k]=mul(a,k<<(6*h));
    }
    int get(int t)const{return lut[0][t&63]^lut[1][(t>>6)&63]^lut[2][t>>12];}
};
static void buildTrace(){
    trace1[0]={0,-1};
    for(int i=1;i<K;i++){
        int r=half[inv[mul(i,i)]^kappa];
        if(r<0)trace1[i]={-1,-1};
        else{
            int k=mul(r,i);
            if(!k)k=i;
            trace1[i]={log0[k],log0[i]};
        }
        map1[i]=mul(i,inv[unit^mul(i,i)]);
    }
}
using Seven=array<int,7>;
struct Equation{
    int v[9]{};
    int operator[](int i)const{return v[i];}
};
struct Trial{
    int id,u,weight,mode,rows;
    int axes[3];
    Equation M[2];
    vector<Seven> right;
    U sec[38]{};
    int par[7];
    U attempts=0,first=0,solve0=0,joined=0,good=0;
    U H=0,landmarks=0;
    int h0,h1;
    U x;
    int D;
    Scale A,B;
    bool read(){
        if(!(cin>>id>>u>>weight>>mode>>rows))return false;
        for(auto& r:M)for(int i=0;i<(mode?7:9);i++)ensure(bool(cin>>r.v[i]));
        for(int& h:axes)ensure(bool(cin>>h));
        right.resize(rows);
        for(int k=0;k<rows;k++){
            auto& w=right[k];
            for(int j=0;j<7;j++){
                ensure(bool(cin>>w[j])&&w[j]>=0&&w[j]<=37);
                if(k==0)par[j]=w[j]%2;
                else ensure(par[j]==w[j]%2);
            }
            ensure(min(w[0],37-w[0])==weight&&w[1]>0&&w[1]<37);
            sec[w[1]]|=U(1)<<w[2];
        }
        return true;
    }
    static U fix(U a,int h){return h?a^full:a;}
    inline bool early(U y)const{
        y=fix(y,par[1]);
        return (sec[wt(y)]>>wt(x^y))&1;
    }
    void test(U y,U z){
        y=fix(y,par[1]);z=fix(z,par[3]);joined++;
        Seven q={wt(x),wt(y),wt(x^y),wt(z),wt(x^z),wt(y^z),wt(x^y^z)};
        if(find(right.begin(),right.end(),q)==right.end())return;
        good++;
        cout<<"mask "<<id<<" "<<u<<" "<<weight<<" "<<x<<" "<<y<<" "<<z<<"\n";
    }
    inline void put(int t,int u,int v,U old){
        // Recover the element with coordinates u,v relative to 1,theta.
        U r=A.get(u)^B.get(v);
        if(mode){
            if(!early(r))return;
            test(r,A.get(mul(t,u))^B.get(mul(t,v)));
        }else test(old,r);
    }
    inline void recover(int t,int n,int v,U old){
        if(v==0){put(t,sq[n],0,old);return;}
        int w=half[mul(n,inv[mul(v,v)])^kappa];
        if(w<0)return;
        int s=mul(v,w);
        put(t,s,v,old);put(t,s^v,v,old);
    }
    inline int equation(int one,int t,int two,int a,int b,int c)const{
        return (a?one:0)^(b?t:0)^(c?two:0);
    }
    void run_t(int t){
        attempts++;
        U old=0;
        if(!mode){
            old=A.get(t);
            if(!early(old))return;
        }
        first++;
        int t2=mul(t,t);
        int a[2],b[2],c[2];
        for(int j=0;j<2;j++){
            auto& r=M[j];
            a[j]=equation(unit,t,t2,r[0],r[1],r[2]);
            b[j]=(r[3]?unit:0)^(r[4]?t:0);
            c[j]=equation(unit,t,t2,r[5],r[7],r[8])^(r[6]?D:0);
        }
        int det=mul(a[0],b[1])^mul(a[1],b[0]);
        int n=mul(c[0],b[1])^mul(c[1],b[0]);
        int v=mul(c[0],a[1])^mul(c[1],a[0]);
        if(det){
            recover(t,mul(n,inv[det]),mul(v,inv[det]),old);return;
        }
        if(n||v)return;
        int j=(a[0]||b[0])?0:1;
        if(!a[j]&&!b[j]){
            ensure(c[0]||c[1]);
            return;
        }
        solve0++;
        if(a[j]){
            for(int s=0;s<K;s++){
                int w=mul(c[j]^mul(s,b[j]),inv[a[j]]);
                recover(t,w,s,old);
            }
        }else{
            int w=mul(c[j],inv[b[j]]);
            for(int s=0;s<K;s++)put(t,s,w,old);
        }
    }
    void transverse(){
        ensure(id==21&&u==7&&weight==7&&D!=unit&&mode);
        ensure(axes[0]==7&&axes[1]==3&&axes[2]==5);
        const int values[2][7]={{1,0,1,0,1,0,1},{1,1,0,0,0,1,0}};
        for(int i=0;i<2;i++)for(int j=0;j<7;j++)ensure(values[i][j]==M[i][j]);
        Linear18 f;f.init(D^unit);
        attempts+=K;first+=K;
        U vacant=full^x;
        ensure(par[1]==0);
        for(auto w:right)ensure(w[0]+2*weight==44&&w[1]-w[2]+w[0]==2*(w[1]-weight));
        for(int b=1;b<unit;b++){
            int h=b^f.get(map1[b]);
            LiftEntry e=trace1[h];
            if(e.real<0)continue;
            int k=log0[b];
            int c=exp0[e.real+L-k],d=e.imag<0?0:exp0[e.imag+L-k];
            U t=A.get(c)^B.get(d),s=d?A.get(d):0;
            if((t&vacant)==vacant&&early(t)){
                int a=c^exp0[e.real+k],l=d?d^exp0[e.imag+k]:0;
                test(t,A.get(a)^B.get(l));
            }
            t^=s;
            if(d&&(t&vacant)==vacant&&early(t)){
                int a=c^exp0[e.real+k],l=d^exp0[e.imag+k];
                test(t,A.get(a^l)^B.get(l));
            }
        }
    }
    void real(){
        // Enumerate all 18-bit scalars with the two high six-bit
        // chunks fixed. Filter using the two prescribed weights.
        attempts+=K;
        for(int i=0;i<64;i++)for(int j=0;j<64;j++){
            U y=A.table[2][i]^A.table[1][j]^(par[1]?full:0);
            for(int k=0;k<64;k++){
                U z=y^A.table[0][k];
                if(!(sec[wt(z)]>>wt(z^x)&1))continue;
                attempts--;run_t(i*4096+j*64+k);
            }
        }
    }
    void visit(U a){
        // Project odd masks to even representatives by adding the all-one word.
        U r=normrep(a);
        x=fix(r,par[0]);
        ensure(wt(x)==right[0][0]);
        int norm=rval(prod(r,dec(r,36)));
        ensure(norm);
        D=inv[norm];A.init(r);B.init(prod(theta,r));
        if(id==17){
            // The second row at t is 1+t+t^2 + D = 0.
            int h=half[unit^D];
            if(h>=0){run_t(h);run_t(h^unit);}
        }else if(id==31){
            // The equations are n+v=D and (1+t)(n+v)=0.
            run_t(unit);
        }else if(!mode)real();
        else if(id==21&&u==7&&weight==7)transverse();
        else for(int t=0;t<K;t++)run_t(t);
    }
    void normalized(U a){
        // Each non-singleton support can be placed at 0 and 1.
        int stab=0;
        if(weight==1)stab=36;
        else for(U b=a;b;b&=b-1){
            int i=__builtin_ctzll(b);
            U m=rot(a,37-i);
            for(U k=m-1;k;k&=k-1){
                int v=__builtin_ctzll(k),d=1;
                while(v*d%37!=1)d++;
                U h=dec(m,d);
                if(h<a)return;
                stab+=h==a;
            }
        }
        ensure(stab>0&&1332%stab==0);
        landmarks+=1332/stab;
        if(h0<=int(H)&&int(H)<h1)visit(a);
        H++;
    }
    void choose(U a,int from,int left){
        if(!left){normalized(a);return;}
        for(int j=from;j<=37-left;j++)choose(a|(U(1)<<j),j+1,left-1);
    }
    void run(){
        if(weight==1)normalized(1);else choose(3,2,weight-2);
        U z=1;
        for(int i=1;i<=weight;i++)z=z*(38-i)/i;
        ensure(landmarks==z);
        cout<<"end "<<id<<" "<<u<<" "<<weight<<" "<<H<<" "<<landmarks<<" "<<attempts
            <<" "<<first<<" "<<solve0<<" "<<joined<<" "<<good<<endl;
    }
};
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    auto start=clock();init();buildTrace();
    cerr<<"setup "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    int k=0;
    for(;;){
        Trial q{};
        if(!q.read())break;
        q.h0=(argc>=2?atoi(argv[1]):0);
        q.h1=(argc>=3?atoi(argv[2]):1000000000);
        ensure(q.h0<q.h1);
        start=clock();q.run();
        cerr<<"job "<<k++<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    ensure(cin.eof());
}
