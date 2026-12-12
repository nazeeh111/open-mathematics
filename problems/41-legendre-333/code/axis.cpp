// Search lifts of an order-three invariant 111-pair. Use six lists for the
// two rows and the three residue classes mod 3. Selected hash buckets are
// exploratory only. No negative conclusion is inferred from an empty bucket.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Col=array<U,3>;
using Point=array<int,6>;
using Row=array<int,333>;
static U seed,wt[12];
// The coefficients give the increments inside each triple under j -> 10j.
static int mode,twist[6];
static int profiles,record_limit,recorded;
static set<array<int,18>> seen;
static void need(bool t){if(!t){cerr<<"bad input or lift\n";exit(1);}}
static U rnd(){
    U z=(seed+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
static int overlap(const Col& a,const Col& b,int r,int j){
    int u=0;
    for(int t=0;t<3;++t){
        U m=b[(t+r)%3];
        u+=__builtin_popcountll(a[t]&((m>>j)|(m<<(37-j))));
    }
    return u;
}
struct Member {Col row; U key; int mass;};
struct Pair {int i,j; U key;};
static vector<Member> lists[6];
static Row input[2],best[2];
static int bestscore=1000000,exact=0,minmiss=167,success=0;
static void fill_list(int g){
    int t=g%3;
    struct Orbit {int j,degree;};
    vector<Orbit> variables;
    Col fixed{};
    // A bit is a negative sign. The input supplies only fiber counts.
    for(int j=0;j<37;++j){
        if(j>10*j%37||j>26*j%37)continue;
        int n=0;
        for(int k=0;k<3;++k)n+=input[g/3][(37*(t+3*k)+297*j)%333];
        if(n==1||n==2)variables.push_back({j,n});
        if(n>=2)for(int b=0,y=j;b<3;++b,y=y*10%37)
            for(int k=0;k<3;++k)fixed[k]|=U(1)<<y;
    }
    need(!variables.empty());
    int count=1;
    const bool prescribed=mode==11;
    int target[3]={};
    if(prescribed)for(int i=0;i<333;++i)if(i%3==t)
        target[i%9/3]+=input[g/3][i];
    for(int i=prescribed?0:1;i<int(variables.size());++i)count*=3;
    for(int k=0;k<count;++k) {
        Col a=fixed;
        int z=prescribed?k:3*k;
        for(auto var:variables){
            int d=z%3;z/=3;
            if(!var.j){need(!twist[g]);a[d]^=1;}
            else for(int b=0,j=var.j;b<3;++b,j=j*10%37)a[(d+b*twist[g])%3]^=U(1)<<j;
        }
        if(prescribed && (__builtin_popcountll(a[0])!=target[0] ||
                           __builtin_popcountll(a[1])!=target[1] ||
                           __builtin_popcountll(a[2])!=target[2]))continue;
        U key=0;
        int mass=0;
        for(int s=0;s<6;++s) {
            int u=overlap(a,a,0,1<<s);
            mass+=u;
            key+=wt[s]*u+wt[6+s]*overlap(a,a,1,1<<s);
        }
        lists[g].push_back({a,key,mass});
        if(twist[g])need(mass==lists[g][0].mass);
    }
}
static int eval(const Row* x,int s){
    int n=-165;
    for(int t=0;t<2;++t)for(int i=0;i<333;++i)n+=x[t][i]*x[t][(i+s)%333];
    return n;
}
static void capture(const Col v[6]){
    array<int,18> key;
    Row z[2];
    for(int t=0;t<2;++t) {
        array<int,9> q{},least;
        for(int i=0;i<333;++i) {
            z[t][i]=int(v[3*t+i%3][i%9/3]>>(i%37)&1);
            q[i%9]+=1-2*z[t][i];
        }
        least=q;
        for(int d:{1,8})for(int b=0;b<9;++b){
            array<int,9> y;
            for(int i=0;i<9;++i)y[i]=q[(d*i+b)%9];
            least=min(least,y);
        }
        copy(least.begin(),least.end(),key.begin()+9*t);
    }
    if(!seen.insert(key).second)return;
    int score=0,miss=0;
    for(int s=1;s<=166;++s){
        int u=eval(z,s);score+=u*u;miss+=u!=0;
        if(gcd(s,333)!=1)need(u==0);
    }
    cout<<"profile "<<seen.size()<<" "<<miss<<" "<<score<<"\n";
    for(const auto& row:z){for(int i:row)cout<<(i?'-':'+');cout<<"\n";}
    cout.flush();
}
static void hit(const Point& a) {
    Col v[6];
    for(int g=0;g<6;++g)v[g]=lists[g][a[g]].row;
    for(int s=0;s<6;++s)for(int d=0;d<3;++d){
        int sum=0;
        for(auto& c:v)sum+=overlap(c,c,d,1<<s);
        if(sum!=165)return;
    }
    ++exact;
    if(profiles){capture(v);return;}
    // Restore every relative cyclic rotation. The global rotations of the two
    // rows are independent translations by multiples of 3 in the 9-coordinate.
    int b[6][3][37];
    for(int g=0;g<6;++g)for(int d=0;d<3;++d)for(int j=0;j<37;++j)
        b[g][d][j]=overlap(v[g],v[g%3==2?g-2:g+1],(g%3==2)+d,j);
    for(int k=0;k<(mode==11?1:81);++k) {
        int shift[6]={0,k%3,k/3%3,0,k/9%3,k/27};
        int score=0,miss=0;
        bool ok=true;
        for(int t=0;t<3&&ok;++t) {
            int sum=0;
            for(int j=0;j<=36;++j) {
                int c=-165;
                for(int g=0;g<6;++g)c+=b[g][(3+t+shift[g%3==2?g-2:g+1]-shift[g])%3][j];
                if(!j&&c){ok=false;break;}
                sum+=c;score+=c*c;miss+=c!=0;
            }
            if(sum)ok=false;
        }
        if(!ok)continue;
        ++success;
        if(!record_limit&&score>=bestscore&&miss>=minmiss)continue;
        for(int r=0;r<2;++r)for(int i=0;i<333;++i) {
            int g=3*r+i%3;
            best[r][i]=int(v[g][(i%9/3+shift[g])%3]>>(i%37)&1);
        }
        int full=0;
        for(int s=1;s<=166;++s){
            int q=eval(best,s);
            if(gcd(s,333)!=1)need(q==0);
            full+=q*q;
        }
        need(full==score);
        bestscore=min(bestscore,score);
        minmiss=min(minmiss,miss);
        cout<<(record_limit?"record ":"improvement ")<<exact<<" "<<miss<<" "<<full<<"\n";
        for(const auto& w:best){for(int j:w)cout<<(j?'-':'+');cout<<"\n";}
        cout.flush();
        if(record_limit){++recorded;return;}
    }
}
static U mix(U x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    return (x^(x>>27))*0x94d049bb133111ebULL;
}
int main(int argc,char** argv) {
    if(argc!=6&&argc!=7)return 1;
    mode=atoi(argv[1]);seed=strtoull(argv[2],nullptr,10);
    if(argc==7){
        int count=atoi(argv[6]);need(count>0);
        if(mode==121||mode==211)profiles=count;
        else record_limit=count;
    }
    int reps=atoi(argv[3]),bits=atoi(argv[4]),size=atoi(argv[5]);
    need(reps>0&&bits>=5&&bits<=23&&size>0&&size<=1000000);
    switch(mode){
        case 121: twist[1]=twist[4]=1;twist[2]=twist[5]=2;break;
        case 211: twist[1]=twist[4]=2;twist[2]=twist[5]=1;break;
        case 3: twist[1]=twist[5]=1;twist[2]=twist[4]=2;break;
        case 4: twist[1]=twist[2]=1;twist[4]=twist[5]=2;break;
        case 5: twist[1]=twist[2]=twist[4]=twist[5]=1;break;
        case 10: case 11: break; // 11 prescribes both length-nine projections
        default: return 1;
    }
    for(auto& w:input){
        string s;cin>>s;need(s.size()==333);
        for(int i=0;i<333;++i){need(s[i]=='+'||s[i]=='-');w[i]=s[i]=='-';}
        need(accumulate(w.begin(),w.end(),0)==166);
        for(int i=0;i<111;++i) {
            int j=10*i%111;
            need(w[i]+w[i+111]+w[i+222]==w[j]+w[j+111]+w[j+222]);
        }
    }
    U target=0;
    for(U& w:wt){w=rnd();target+=w*165;}
    for(int g=0;g<6;++g){fill_list(g);need(!lists[g].empty());}
    int mass=6*165;
    vector<int> order={1,2,4,5};
    for(int g:order)mass-=lists[g][0].mass;
    sort(order.begin(),order.end(),[](int i,int j){
        return make_pair(lists[i].size(),i)>make_pair(lists[j].size(),j);
    });
    int p=order[0],q=order[1],r=order[2],s=order[3];
    map<int,vector<int>> center;
    for(int i=0;i<(int)lists[3].size();++i)center[mode==10||mode==11?0:lists[3][i].mass].push_back(i);
    vector<Pair> zero;
    // Reservoir sample distinct eligible zero-residue pairs.
    U n=0;
    if(mode==10||mode==11){
        U count=lists[0].size()*lists[3].size();
        U a=rnd()%count,b=count==1?1:1+rnd()%(count-1);
        while(gcd(b,count)!=1)b=b%count+1;
        for(U u=0;u<min(U(size),count);++u,a=(a+b)%count){
            int i=int(a/lists[3].size()),j=int(a%lists[3].size());
            zero.push_back({i,j,lists[0][i].key+lists[3][j].key});
        }
        n=count;
    }else for(int i=0;i<(int)lists[0].size();++i)
        for(int j:center[mass-lists[0][i].mass]){
            Pair z={i,j,lists[0][i].key+lists[3][j].key};
            ++n;
            if(zero.size()<size_t(size))zero.push_back(z);
            else {U a=rnd()%n;if(a<zero.size())zero[a]=z;}
        }
    cout<<"sizes";for(auto& v:lists)cout<<" "<<v.size();
    cout<<" central "<<n<<endl;
    if(!n)return 0;
    int mod=1<<bits,mask=mod-1;
    vector<vector<Pair>> auxiliary(mod);
    U all=lists[r].size()*lists[s].size();
    U start=rnd()%all,step=all==1?1:1+rnd()%(all-1);
    while(gcd(step,all)!=1)step=step%all+1;
    for(U t=0,k=start;t<min(all,U(size));++t,k=(k+step)%all){
        int i=int(k/lists[s].size()),j=int(k%lists[s].size());
        U key=lists[r][i].key+lists[s][j].key;
        auxiliary[key&mask].push_back({i,j,key});
    }
    vector<vector<int>> right(mod);
    for(int j=0;j<int(lists[q].size());++j)right[lists[q][j].key&mask].push_back(j);
    struct Node {U key;int i,j,prev;};
    vector<Node> index;
    U left=0,probes=0;
    size_t cap=1;
    while(cap<2*(1+lists[p].size()*lists[q].size()/mod))cap*=2;
    vector<int> heads(cap,-1);
    U bias=rnd()&mask;
    for(int turn=0;turn<min(mod,reps)&&bestscore!=0;++turn) {
        if((profiles&&int(seen.size())>=profiles)||(record_limit&&recorded>=record_limit))break;
        U val=(bias+U(turn)*49579)&mask;
        index.clear();
        fill(heads.begin(),heads.end(),-1);
        for(int i=0;i<int(lists[p].size());++i){
            U a=lists[p][i].key;
            for(int j:right[(val-a)&mask]){
                U key=a+lists[q][j].key;
                int& pos=heads[mix(key)&(cap-1)];
                index.push_back({key,i,j,pos});pos=int(index.size())-1;
            }
        }
        left+=index.size();
        for(auto& z:zero)for(auto& y:auxiliary[(target-val-z.key)&mask]) {
            ++probes;
            U key=target-z.key-y.key;
            for(int k=heads[mix(key)&(cap-1)];k>=0;k=index[k].prev)if(key==index[k].key){
                Point a;
                a[0]=z.i;a[3]=z.j;a[r]=y.i;a[s]=y.j;a[p]=index[k].i;a[q]=index[k].j;
                if(!record_limit||recorded<record_limit)hit(a);
            }
        }
    }
    if(profiles)cout<<"covered "<<left<<" "<<probes<<" "<<exact<<" "<<seen.size()<<"\n";
    else cout<<"done "<<left<<" "<<probes<<" "<<exact<<" "<<success<<" "<<minmiss<<" "<<bestscore<<"\n";
}
