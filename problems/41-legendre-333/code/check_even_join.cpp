// Complete the two unknown columns of Fourier values. The last column
// comes from a direct enumeration of triples over the seven-letter alphabet.
#include "even_ball.hpp"
#include <fstream>
#include <unordered_map>
using namespace independent;
using namespace std;
namespace {
int tag,highcost;
System sys[3];
Basis multi[3];
Margins possible;
struct Target{C v;int low,high;};
vector<Target> centers;
struct Local{P third;int trits[3];};
vector<Local> preimage[49][49];
void precompute(){
    vector<P> alpha;
    for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)if(norm(a,b)<=1)
        alpha.push_back({a,b});
    for(P x:alpha)for(P y:alpha)for(P z:alpha){
        Triple values;
        for(int e=0;e<3;e++)values[e]=independent::plus(x,independent::plus(times(y,e),times(z,-e)));
        preimage[code(values[0])][code(values[1])].push_back(
          {values[2],{rem(x[0]+x[1]),rem(y[0]+y[1]),rem(z[0]+z[1])}});
    }
}
struct Item{C value;int energy;};
using Sets=array<vector<Item>,6>;
C sum(C a,C b){
    for(int i=0;i<6;i++){a[i]+=b[i];if(a[i]>=167)a[i]-=167;}
    return a;
}
C diff(C a,C b){
    for(int i=0;i<6;i++){a[i]-=b[i];if(a[i]<0)a[i]+=167;}
    return a;
}
Z packed(const C& a){
    Z u=0;for(int x:a)u=u*167+x;return u;
}
struct Counts{
    Z pairs=0,both=0,lazy=0,shapes=0,splits=0,active=0,tries=0,large=0;
} stats[3];
int mode;
bool control=false;
void finish(const Sets& lists,int e,int lo,int hi){
    ++stats[mode].shapes;
    for(int i=0;i<6;i++){
        ensure(lists[i].size()<=82&&lists[i].size()>0);
    }
    vector<Target> aims;
    if(e)aims.push_back({{},lo,hi});
    else for(auto& c:centers)if(c.low<=c.high-hi)
        aims.push_back({c.v,c.low,c.high-hi});
    if(aims.empty())return;
    ++stats[mode].active;
    unordered_multimap<Z,int> first;
    for(auto& x:lists[0])for(auto& y:lists[1])for(auto& z:lists[2]){
        first.emplace(packed(sum(sum(x.value,y.value),z.value)),x.energy+y.energy+z.energy);
    }
    for(auto& x:lists[3])for(auto& y:lists[4])for(auto& z:lists[5]){
        auto total=sum(sum(x.value,y.value),z.value);
        int cost=x.energy+y.energy+z.energy;
        for(auto& target:aims){
            if(cost>target.high)continue;
            ++stats[mode].tries;
            auto range=first.equal_range(packed(diff(target.v,total)));
            for(auto it=range.first;it!=range.second;++it){
                int q=it->second+cost;
                if(target.low<=q&&q<=target.high){
                    cout<<"hit "<<tag<<" "<<mode<<" "<<e<<" "<<q<<endl;
                    ensure(control&&q==0);
                }
            }
        }
    }
}
void column(const W& f,const W& s,int e,int a,int b){
    ++stats[mode].pairs;
    int last=tag?3-e:0;
    // If the leading component is one, absorb omega^k into each letter.
    // If the second is two and the leading one is zero, reverse k.
    // Either operation leaves the local negative counts unchanged.
    Sets tables[2];
    int choices=3;
    for(int i=0;i<6;i++){
        auto& l0=preimage[f[i]][s[i]];
        auto& l1=preimage[f[i+6]][s[i+6]];
        auto& l2=preimage[f[i+12]][s[i+12]];
        if(l0.empty()||l1.empty()||l2.empty())return;
        int found=0;
        for(auto& x:l0)for(auto& y:l1)for(auto& z:l2){
            int valid=choices;
            for(int j=0;j<3;j++){
                int p=x.trits[j]+y.trits[j]+z.trits[j];
                int n=rem(-x.trits[j])+rem(-y.trits[j])+rem(-z.trits[j]);
                int m=int(p==3||p==0)+2*int(n==3||n==0);
                if((i&1)&&m!=0&&m!=3)m=3-m;
                valid&=m;
            }
            if(!valid)continue;
            found|=valid;
            V v{};
            for(int t=0;t<2;t++){
                v[i+18*t]=x.third[t];v[i+6+18*t]=y.third[t];v[i+12+18*t]=z.third[t];
            }
            Item atom{sys[last].value(v),norm(x.third)+norm(y.third)+norm(z.third)};
            for(int c=0;c<2;c++)if((valid>>c)&1)tables[c][i].push_back(atom);
        }
        choices&=found;if(!choices)return;
    }
    ++stats[mode].both;
    for(int c=0;c<2;c++)if((choices>>c)&1){
        ++stats[mode].splits;
        if(!tag)finish(tables[c],0,0,a+b);
        else finish(tables[c],last,b+(e==2),highcost-a-b);
    }
}
int key18(const W& v){
    int s=0;
    for(int i=5;i>=0;i--){
        P p=decode(v[i]),q=decode(v[i+6]),r=decode(v[i+12]);
        s=((s*3+rem(p[0]+p[1]))*3+rem(q[0]+q[1]))*3+rem(p[0]+q[0]+r[0]);
    }
    return s;
}
struct Row{
    W w;
    unsigned char q;
    int index,next;
};
vector<Row> rows;
constexpr int H=1<<22;
vector<int> first(H,-1);
int cell(int u){return int((uint32_t(u)*2654435761U)>>10);}
void insert(int q,W w){
    int v=key18(w),j=cell(v);
    rows.push_back({w,(unsigned char)q,v,first[j]});
    first[j]=int(rows.size())-1;
}
template<class F>void read(const char* path,F use){
    ifstream in(path);ensure(bool(in));
    string k,word;
    int n=0,sign;
    while(in>>k){
        if(k=="done"){
            string s;Z m=-1;
            while(in>>s)m=stoll(s);
            ensure(m==n);break;
        }
        ensure(bool(in>>sign>>word));
        int q=stoi(k);W w=encode(word);
        ensure(energy(unpack(w))==q);
        use(q,w);n++;
    }
    ensure(k=="done");
}
struct Link{
    Action f[3],back;
};
Link shifts[3][9];
void prepare(){
    for(int e=1;e<=2;e++)for(int k=0;k<3;k++)for(int a=0;a<3;a++){
        int h=2*k+(e-1),r=(18-h)%18,d=(9-(((1<<r)%9)*a)%9)%9;
        Link& z=shifts[e][3*k+a];
        ensure(z.back.prepare(r,d,{},1));
        for(int t=0;t<3;t++)ensure(z.f[t].prepare(h,a+3*t,{},e));
        for(int j=0;j<18;j++)for(int l=0;l<49;l++){
            P p=decode(l);if(abs(p[0]-p[1])>3)continue;
            W w;w.fill(24);w[j]=l;
            ensure(z.back.apply(z.f[0].apply(w))==w);
        }
    }
}
struct Wide {
    W init;int a,e,lo,hi;
    void operator()(const V& v){
        auto& z=stats[2];
        int b=energy(v);
        if(b<lo||b>hi)return;
        ++z.large;
        if(!possible.mask(v))return;
        W w;
        for(int j=0;j<18;j++)w[j]=code({v[j],v[j+18]});
        ensure(key18(init)==key18(w)&&sys[e].value(v)==C{});
        column(init,w,e,a,b);
    }
};
void process(W w,int q,int e){
    int l=tag?0:q,h=tag?(highcost-q)/2:81-q;
    if(mode==2){
        if(h<46)return;
        ++stats[2].lazy;
        V v=unpack(w);for(int& n:v)n*=-167;
        auto& B=multi[e];B.shorten(v);
        Wide use{w,q,e,max(l,46),h};
        Ball<Wide> ball(B,use);
        ball.run(v,h);
        return;
    }
    if((mode&&h<41)||(!mode&&l>40))return;
    int key=key18(w);
    vector<W> possible_words;
    for(auto& op:shifts[e]){
        int index=key18(op.back.apply(w));
        for(int i=first[cell(index)];i>=0;i=rows[i].next){
            auto& r=rows[i];if(r.index!=index||r.q<l||r.q>h)continue;
            for(auto& f:op.f){
                W y=f.apply(r.w);
                ensure(key18(y)==key);
                possible_words.push_back(y);
            }
        }
    }
    if(possible_words.empty())return;
    sort(possible_words.begin(),possible_words.end());
    auto end=unique(possible_words.begin(),possible_words.end());
    for(auto i=possible_words.begin();i!=end;++i){
        V v=unpack(*i);ensure(sys[e].value(v)==C{});
        column(w,*i,e,q,energy(v));
    }
}
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    control=argc==5&&string(argv[4])=="zero-test";
    ensure((argc==4||control)&&bool(cin>>mode>>tag>>highcost)&&mode>=0&&mode<=2);
    for(auto& ref:sys)ref.read();
    if(mode==2){for(int t=1;t<=2;t++)multi[t].read();possible.init();}
    int n;ensure(bool(cin>>n)&&n==117);
    for(int i=0;i<n;i++){
        C c;int m=0;
        for(int& x:c)ensure(bool(cin>>x));
        for(int j=0;j<6;j+=2)m+=norm(c[j],c[j+1]);
        int k=3*((83-m)/2);
        centers.push_back({sys[0].value(expand(c)),k/3+1,k});
    }
    precompute();prepare();
    if(mode!=2){
        rows.reserve(mode?2074208:336395);
        read(argv[mode+2],insert);
    }
    Z count=0;
    read(argv[1],[&](int q,W w){
       if(tag)process(w,q,1);
       process(w,q,2);
       ++count;
    });
    auto z=stats[mode];
    cout<<"done "<<tag<<" "<<mode<<" "<<count<<" "<<z.pairs<<" "<<z.both<<" "<<z.shapes
        <<" "<<z.active<<" "<<z.tries<<" "<<z.lazy<<" "<<z.large<<endl;
}
