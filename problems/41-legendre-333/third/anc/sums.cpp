// Reconstruct the sums in all 37 columns. No equivalence pruning.
// The 20 linear rows are obtained by changing one letter and taking
// differences of the actual integer lag expressions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
#include <ctime>
using namespace std;
using U=uint64_t;
using Word=array<int,37>;
constexpr int N=55,R=19,groups=7;
constexpr U ONE=((U(1)<<(3*R))-1)/7;
inline U plus3(U x,U y){U z=x+y,w=(z+ONE)&(4*ONE);return z-w+(w>>2);}
int mod(int x){return (x%3+3)%3;}
struct Variable {
    int lo=0,j=0,len=0,score=0,base=0;
    int w[3]={99,99,99};
    U act[3]{};
    bool first=false;
    int at(int d)const{return lo+6*d;}
    void make(bool X,int pos,int u,int v){
        j=pos;first=X;
        for(int c=-3;c<=3;c+=2)if(abs(c+2*u)<=3&&abs(c+2*v)<=3){
            int val=3*c+2*(u+v);
            if(!len)lo=val;
            assert(val==at(len));len++;
            if(len==1||val*val<base)base=val*val;
        }
        assert(len>=1&&len<=4);
        for(int k=0;k<len;k++){
            int z=at(k)*at(k)-base;assert(z%24==0);
            if(k<3){w[k]=(X?2:1)*z/24;score+=64>>w[k];}
            else assert(lo==-9&&at(k)==9);
        }
    }
};
struct Entry{U action,choice;};
struct Mask{
    // Each word marks up to 64 assignments in a suffix table. For
    // each group of three pivots test their *total* cost at levels
    // zero through two. At level three only test their domains.
    U allowed[groups][27][4]{};
    int offset;
};
int packed[512];
U trits[27];
struct Finder{
    Variable v[N];
    int tag,base=1,budget;
    Word x{},y{};
    int A[20][N+1]{};
    vector<int> piv,left,right;
    U start=0;
    vector<vector<Entry>> data;
    vector<vector<Mask>> masks;
    int table[groups][512]{};
    int limit[4][groups],qty[4]{};
    int choice[N]{},ties[N]{};
    long long prefixes=0,pairings=0,admissible=0,margins=0,hits=0;
    void assign(int i,int d){
        auto &a=v[i];int m=a.at(d);
        if(a.first){x[a.j]=m;x[37-a.j]=-m;}else y[a.j]=m;
    }
    array<int,20> values()const{
        array<int,20> out{};
        for(int d=0;d<=18;d++){
            int k=18-(d?0:668);
            for(int j=0;j<37;j++)k+=x[j]*x[(j+d)%37]+y[j]*y[(j+d)%37];
            assert(k%12==0);out[d]=mod(k/12);
        }
        int n=accumulate(y.begin(),y.end(),-1);
        assert(n%6==0);
        out[19]=mod(n/6);
        return out;
    }
    void prepare(){
        x[0]=1;
        for(int i=0;i<N;i++){
            int a,b;cin>>a>>b;assert(cin);
            v[i].make(i<18,i<18?i+1:i-18,a,b);
            base+=v[i].base*(1+(i<18));
            assign(i,0);
        }
        assert(base<=650&&(650-base)%24==0);
        budget=(650-base)/24;
        auto q=values();
        for(int i=0;i<20;i++)A[i][N]=mod(-q[i]);
        vector<int> order;
        for(int j=N-1;j>=0;j--)if(v[j].len>1){
            order.push_back(j);
            for(int t=1;t<v[j].len;t++){
                assign(j,t);
                auto r=values();
                for(int h=0;h<20;h++){
                    if(t==1)A[h][j]=mod(r[h]-q[h]);
                    assert(mod(r[h]-q[h])==mod(t*A[h][j]));
                }
            }
            assign(j,0);
        }
        // Prefer pivots with many inexpensive values, breaking ties
        // by the reverse of the natural column order.
        stable_sort(order.begin(),order.end(),[&](int i,int j){return v[i].score>v[j].score;});
        vector<int> free;
        for(int j:order){
            int p=piv.size(),r=19;
            while(r>=p&&!A[r][j])r--;
            if(r<p){free.push_back(j);continue;}
            swap(A[p],A[r]);
            if(A[p][j]==2)for(int&u:A[p])u=mod(-u);
            for(int h=0;h<20;h++)if(h!=p){
                int a=A[h][j];
                for(int i=0;i<=N;i++)A[h][i]=mod(A[h][i]-a*A[p][i]);
            }
            piv.push_back(j);
        }
        assert(piv.size()==R);
        for(int c:A[R])assert(!c);
        int idx[R];iota(idx,idx+R,0);
        sort(idx,idx+R,[&](int a,int b){
            auto &u=v[piv[a]],&w=v[piv[b]];
            if(u.len!=w.len)return u.len<w.len;
            return u.score<w.score;
        });
        vector<int> p;
        for(int h=0;h<R;h++){
            int u=idx[h];p.push_back(piv[u]);
            for(int l=0;l<R;l++)assert(A[u][piv[l]]==(l==u));
            start|=U(A[u][N])<<(3*h);
            for(int f:free)for(int d=0;d<3;d++)v[f].act[d]|=U(mod(-d*A[u][f]))<<(3*h);
        }
        piv=p;
        int volume=1;
        for(int j:free){
            int m=min(v[j].len,3);
            if(volume*m<=28000){volume*=m;right.push_back(j);}
            else left.push_back(j);
        }
        reverse(left.begin(),left.end());
        for(int z=0;z<groups;z++){
            int best=0;
            for(int l=0;l<27;l++){
                int k=0;
                for(int j=0;j<3&&3*z+j<R;j++)
                    k+=v[piv[3*z+j]].w[(trits[l]>>(3*j))&7];
                table[z][trits[l]]=k;
                best=max(k,best);
            }
            for(int h=0;h<4;h++)if(best>(h<3?h:90))limit[h][qty[h]++]=z;
        }
        data.resize(budget+1);masks.resize(budget+1);
        suffix(0,0,0,0);
        for(int b=0;b<=budget;b++){
            auto &a=data[b];
            // Avoid constructing masks for tiny suffix classes.
            if(a.size()<16)continue;
            auto &q=masks[b];q.resize((a.size()+63)/64);
            for(int l=0;l<int(a.size());l++){
                U x=a[l].action;auto&row=q[l/64];
                row.offset=(l/64)*64;
                for(int z=0;z<groups;z++,x>>=9){
                    for(int t=0;t<27;t++){
                        int cost=table[z][plus3(x&511,trits[t])];
                        if(cost>=99)continue;
                        for(int j=min(3,cost);j<4;j++)row.allowed[z][t][j]|=U(1)<<(l%64);
                    }
                }
            }
        }
    }
    void suffix(int k,int b,U y,U s){
        if(k==int(right.size())){data[b].push_back({y,s});return;}
        auto&r=v[right[k]];
        for(int t=0;t<3;t++)if(b+r.w[t]<=budget)
            suffix(k+1,b+r.w[t],plus3(y,r.act[t]),s|(U(t)<<(2*k)));
    }
    void exact(int z){
        if(z){
            int i=ties[z-1];
            assign(i,0);exact(z-1);
            assign(i,3);exact(z-1);return;
        }
        ++admissible;
        if(accumulate(y.begin(),y.end(),0)!=1)return;
        ++margins;
        for(int d=1;d<=18;d++){
            int a=18;
            for(int j=0;j<37;j++)a+=x[j]*x[(j+d)%37]+y[j]*y[(j+d)%37];
            if(a)return;
        }
        cout<<"pair "<<tag;for(int z:x)cout<<" "<<z;for(int z:y)cout<<" "<<z;
        cout<<"\n";hits++;
    }
    inline void test(U x,const Entry& y,int room){
        U w=plus3(x,y.action);int cost=0;
        for(int h=0;h<groups;h++)cost+=table[h][(w>>(9*h))&511];
        if(cost!=room)return;
        int nt=0;
        for(int i:piv){choice[i]=w&7;w>>=3;}
        w=y.choice;
        for(int i:right){choice[i]=w&3;w>>=2;}
        for(int i=0;i<N;i++){
            int t=choice[i];
            assert(t<v[i].len);
            if(t==0&&v[i].len==4)ties[nt++]=i;
            assign(i,t);
        }
        exact(nt);
    }
    void match(U x,int room){
        prefixes++;
        int h[groups];for(int i=0;i<groups;i++)h[i]=packed[(x>>(9*i))&511];
        for(int b=0;b<=room;b++){
            const auto&v=data[b];
            if(v.empty())continue;
            int need=room-b,lv=min(3,need);
            pairings+=v.size();
            if(v.size()<16||!qty[lv]){
                for(auto&e:v)test(x,e,need);
            }else{
                for(auto&z:masks[b]){
                    U q=~U(0);
                    for(int j=0;j<qty[lv]&&q;j++){
                        int g=limit[lv][j];
                        q&=z.allowed[g][h[g]][lv];
                    }
                    while(q){
                        test(x,v[z.offset+__builtin_ctzll(q)],need);
                        q&=q-1;
                    }
                }
            }
        }
    }
    void prefix(int j,U x,int room){
        if(j==int(left.size())){match(x,room);return;}
        int f=left[j];
        for(int i=0;i<3;i++)if(v[f].w[i]<=room){
            choice[f]=i;
            prefix(j+1,plus3(x,v[f].act[i]),room-v[f].w[i]);
        }
    }
    void run(){
        prepare();prefix(0,start,budget);
        cout<<"done "<<tag<<" "<<budget<<" "<<prefixes<<" "<<pairings<<" "
            <<admissible<<" "<<margins<<" "<<hits<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);
    for(int i=0;i<27;i++){
        int j=i%3+8*(i/3%3)+64*(i/9);packed[j]=i;trits[i]=j;
    }
    int tag;
    while(cin>>tag){
        auto t=clock();
        Finder f;f.tag=tag;f.run();
        cerr<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
}
