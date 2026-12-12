// Symmetric columns (multiplier 73). A sampled four-list search for
// compatible signs. Ratios and ranks in empty shards have no proof value.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Block=array<U,3>;
using Orient=array<int,18>;
using Row=array<int,333>;
static int x[6][3],r[2][111],half[6][19];
static vector<Orient> orders;
static U cap,state,weight[19],target;
struct Record {Block a;U key;};
static vector<Record> lists[6];
static void need(bool x){if(!x){cerr<<"invalid mirror data or state\n";exit(1);}}
static U mix(U z){
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
static U rnd(){return mix(state+=0x9e3779b97f4a7c15ULL);}
static int pop(U z){return __builtin_popcountll(z);}
static int paf(const Block& a,int s){
    int v=0;
    for(U m:a)v+=pop(m&((m>>s)|(m<<(37-s))));
    return v;
}
static void orientations(Orient& o,int g){
    if(g<6){
        int pos=3*g;
        iota(o.begin()+pos,o.begin()+pos+3,0);
        do{
            // Two shifts by multiples of three, then common scaling by 4.
            if((g==0||g==3||g==1)&&o[pos]!=0)continue;
            orientations(o,g+1);
        }while(next_permutation(o.begin()+pos,o.begin()+pos+3));
        return;
    }
    int a[2][9];
    for(int i=0;i<18;++i) a[i/9][i/3%3+3*(i%3)]=x[i/3][o[i]];
    for(int s=0;s<=4;++s){
        int v=0;
        for(auto& w:a)for(int j=0;j<9;++j)v+=w[j]*w[(j+s)%9];
        if(v!=(s?-74:594))return;
    }
    orders.push_back(o);
}
struct Variable {int delta; U mask;};
static void create(int g){
    Block base{};
    int rem[3];
    for(int i=0;i<3;++i){
        need(x[g][i]%2&&abs(x[g][i])<=21);
        rem[i]=(37-x[g][i])/2;
        base[i]=rem[i]&1;
    }
    vector<Variable> vars;
    int plus=0,minus=0;
    for(int j=0;j<=18;++j){
        int i=(37*(g%3)+75*j)%111;
        int u=r[g/3][i];
        need(abs(u)==3||abs(u)==1);
        need(r[g/3][(37*(g%3)+75*(37-j))%111]==u);
        int k=(3-u)/2;
        half[g][j]=k;
        if(!j){need(int(base[0]+base[1]+base[2])==k);continue;}
        U a=(U(1)<<j)|(U(1)<<(37-j));
        if(k>1)for(U& v:base)v|=a;
        if(k==1||k==2){
            vars.push_back({k==1?1:-1,a});
            plus+=k==1;minus+=k==2;
        }
    }
    for(int i=0;i<3;++i)rem[i]=(rem[i]-pop(base[i]))/2;
    need(rem[0]+rem[1]+rem[2]==plus-minus);
    U seen=0;
    auto visit=[&](auto& self,Block a,int j,int p,int m)->void {
        if(j<int(vars.size())){
            Variable z=vars[j];
            p-=z.delta==1;m-=z.delta<0;
            for(int i=0;i<3;++i){
                rem[i]-=z.delta;
                if(rem[0]>=-m&&rem[0]<=p&&rem[1]>=-m&&rem[1]<=p&&rem[2]>=-m&&rem[2]<=p){
                    a[i]^=z.mask;
                    self(self,a,j+1,p,m);
                    a[i]^=z.mask;
                }
                rem[i]+=z.delta;
            }
            return;
        }
        for(int i=1;i<3;++i)if(x[g][i-1]==x[g][i]&&a[i-1]>a[i])return;
        ++seen;
        if(seen<=cap)lists[g].push_back({a,0});
        else if(U pick=rnd()%seen;pick<cap)lists[g][pick].a=a;
    };
    visit(visit,base,0,plus,minus);
    cout<<"group "<<g<<" "<<seen<<" sampled "<<lists[g].size()<<endl;
    for(auto& record:lists[g]){
        U h=0;
        for(int s=1;s<=18;++s){
            // The involution j -> -s-j fixes one term, whose value is known.
            int w=(s&1)?(37-s)/2:s/2;
            int f=paf(record.a,s)-half[g][w];
            need(f>=0 && f%2==0);
            h+=weight[s]*(f/2);
        }
        record.key=h;
    }
    need(!lists[g].empty());
}
static int collisions,success,bestmiss=167,bestscore=1000000;
static void check(const int id[6]){
    Block a[6];
    for(int g=0;g<6;++g)a[g]=lists[g][id[g]].a;
    for(int j=1;j<=18;++j){
        int s=0;
        for(auto& v:a)s+=paf(v,j);
        if(s!=165)return;
    }
    ++collisions;
    for(auto& o:orders){
        U v[2][9];
        for(int j=0;j<18;++j)v[j/9][j/3%3+3*(j%3)]=a[j/3][o[j]];
        bool ok=true;
        for(int s:{1,2,3,4}){
            int k=0;
            for(auto& z:v)for(int j=0;j<9;++j)k+=pop(z[j]&z[(j+s)%9]);
            if(k!=165){ok=false;break;}
        }
        if(!ok)continue;
        ++success;
        Row full[2];
        for(int t=0;t<2;++t)for(int i=0;i<333;++i)full[t][i]=int(v[t][i%9]>>(i%37)&1);
        int score=0,miss=0;
        for(int s=1;s<=166;++s){
            int k=-165;
            for(auto& z:full)for(int j=0;j<333;++j)k+=z[j]*z[(j+s)%333];
            if(gcd(s,333)!=1)need(!k);
            score+=k*k;miss+=k!=0;
        }
        if(miss>=bestmiss&&score>=bestscore)continue;
        bestmiss=min(bestmiss,miss);bestscore=min(bestscore,score);
        cout<<"improvement "<<collisions<<" "<<miss<<" "<<score<<"\n";
        for(auto& z:full){for(int s:z)cout<<(s?'-':'+');cout<<"\n";}
        cout.flush();
    }
}
struct Walk {
    int i,j,k;
    U span,start,step,length;
    vector<int> head,link;
    Walk(int a,int b,int c,U samples,unsigned mask):i(a),j(b),k(c){
        span=lists[j].size()*lists[k].size();
        length=min(span,samples);start=rnd()%span;
        step=1+rnd()%span;
        while(gcd(step,span)!=1)step=step%span+1;
        head.assign(mask+1,-1);link.resize(lists[i].size());
        for(int h=0;h<int(lists[i].size());++h){
            int& w=head[unsigned(lists[i][h].key)&mask];
            link[h]=w;w=h;
        }
    }
    template<class Callback>
    void visit(U t,unsigned mask,Callback fun){
        U h=start;
        for(U m=0;m<length;++m){
            int b=int(h/lists[k].size()),c=int(h%lists[k].size());
            U v=lists[j][b].key+lists[k][c].key;
            for(int a=head[unsigned(t-v)&mask];a>=0;a=link[a])
                fun(a,b,c,v+lists[i][a].key);
            h+=step;if(h>=span)h-=span;
        }
    }
};
struct Hit {U key; int a,b,c,prev;};
int main(int argc,char** argv){
    if(argc!=6)return 1;
    state=strtoull(argv[1],nullptr,10);
    int trials=atoi(argv[2]),bits=atoi(argv[3]);
    U samples=strtoull(argv[4],nullptr,10);
    cap=strtoull(argv[5],nullptr,10);
    need(6<=bits&&bits<=25&&0<samples&&samples<=50000000&&0<cap&&cap<=5000000);
    for(auto& z:x)for(int& t:z)cin>>t;
    for(auto& z:r)for(int& t:z)cin>>t;
    need(bool(cin));
    for(int j=0;j<111;++j){
        int s=0;
        for(auto& z:r)for(int i=0;i<111;++i)s+=z[i]*z[(i+j)%111];
        need(s==(j?-6:662));
    }
    for(int s=1;s<=18;++s){
        weight[s]=rnd();
        target+=78*weight[s];
    }
    Orient o{};
    orientations(o,0);
    cout<<"orientations "<<orders.size()<<endl;
    need(orders.size()>0);
    vector<int> g={0,1,2,3,4,5};
    for(int j:g)create(j);
    for(int s=1;s<=18;++s){
        int k=0;for(auto& h:half)k+=h[s];need(k==9);
    }
    sort(g.begin(),g.end(),[](int i,int j){
        return make_pair(lists[i].size(),i)>make_pair(lists[j].size(),j);
    });
    unsigned mask=(1u<<bits)-1;
    Walk left(g[0],g[2],g[5],samples,mask),right(g[1],g[3],g[4],samples,mask);
    U size=left.length*lists[left.i].size()/(mask+1);
    need(size<=8500000);
    U buckets=1;
    while(buckets<2*size)buckets*=2;
    vector<int> table(buckets,-1);
    vector<Hit> points;points.reserve(size+size/10+2000);
    U bias=rnd(),count=0,probes=0;
    for(int step=0;step<trials&&bestscore>0;++step){
        U chunk=(bias+49579ULL*step)&mask;
        fill(table.begin(),table.end(),-1);
        points.clear();
        left.visit(chunk,mask,[&](int a,int b,int c,U key){
            int &p=table[mix(key)&(buckets-1)];
            points.push_back({key,a,b,c,p});p=int(points.size()-1);
        });
        count+=points.size();
        right.visit(target-chunk,mask,[&](int a,int b,int c,U key){
            ++probes;
            key=target-key;
            for(int p=table[mix(key)&(buckets-1)];p>=0;p=points[p].prev)if(points[p].key==key){
                int id[6];
                id[left.i]=points[p].a;id[left.j]=points[p].b;id[left.k]=points[p].c;
                id[right.i]=a;id[right.j]=b;id[right.k]=c;
                check(id);
            }
        });
        cout<<"turn "<<step<<" "<<points.size()<<" "<<collisions<<" "<<success<<endl;
    }
    cout<<"done "<<count<<" "<<probes<<" "<<collisions<<" "<<success<<" "<<bestmiss<<" "<<bestscore<<"\n";
}
