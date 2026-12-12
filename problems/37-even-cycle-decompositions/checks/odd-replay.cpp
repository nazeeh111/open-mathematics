// Independent proof reader for the stream at order seventeen.
// Read one graph6 stream on standard input and the corresponding proof file.
// The last stage combines only the sorted outputs of successful part runs.
#define CATALOGUE_LIBRARY
#include "catalogue.cpp"
#include <charconv>
#include <queue>

namespace order17 {
using U64=uint64_t;
constexpr Set universe=131071;
inline void test(bool value,const char* reason){if(!value)throw runtime_error(reason);}
struct Stats {
    U64 rows=0,single=0,several=0,cuts=0,direct=0,words=0;
    Mass mass=0;
    void print()const {
        cout<<"order records labelled single combined cut explicit words\n";
        cout<<"17 "<<rows<<' '<<decimal(mass)<<' '<<single<<' '<<several<<' '
            <<cuts<<' '<<direct<<' '<<words<<'\n';
    }
};
struct Graph17 {
    Set adj[17]{};
    Mass least=~Mass(0);
    U64 autos=0;
    explicit Graph17(const string& s) {
        test(s.size()==24 && s[0]=='P',"graph6 order or length");
        int a=0,j=1;
        for(int p=1;p<=23;p++) {
            int z=int(s[p])-63;
            test(z>=0 && z<64,"graph6");
            for(int digit=32;digit;digit>>=1) {
                if(j==17){test(!(z&digit),"padding");continue;}
                if(z&digit){adj[a]|=point(j);adj[j]|=point(a);}
                if(++a==j){++j;a=0;}
            }
        }
        for(Set mask:adj)test(weight(mask)==4,"degree");
    }
    struct Cells {
        Set rows[17];
        int length=0;
        // Within a cell order the distinct colours increasingly.
        void split(Set members,const U64 (&col)[17]) {
            if(!(members&(members-1))){rows[length++]=members;return;}
            int base=length;
            for(Set s=members;s;s&=s-1) {
                int v=first(s),i=base;
                while(i<length && col[first(rows[i])]<col[v])++i;
                if(i<length && col[first(rows[i])]==col[v])rows[i]|=point(v);
                else {
                    for(int k=length;k>i;--k)rows[k]=rows[k-1];
                    rows[i]=point(v);++length;
                }
            }
        }
    };
    void individualize(Cells cells) {
        while(cells.length!=17) {
            // Neighbour counts are base-16 digits. A digit never exceeds 4.
            U64 col[17]{};
            for(int i=0;i<cells.length;++i) {
                U64 inc=U64(1)<<(4*i);
                for(Set q=cells.rows[i];q;q&=q-1)
                    for(Set s=adj[first(q)];s;s&=s-1)col[first(s)]+=inc;
            }
            Cells next{};
            for(int i=0;i<cells.length;++i)next.split(cells.rows[i],col);
            if(next.length==cells.length)break;
            cells=next;
        }
        if(cells.length==17) {
            // The unrecorded last vertex is determined by the other
            // sixteen and all required degrees.
            Mass code=0;Set pos[17]{};
            for(int i=0;i<16;i++) {
                int v=first(cells.rows[i]);Set mask=0;
                for(Set p=adj[v];p;p&=p-1)mask|=pos[first(p)];
                code=(code<<i)|mask;
                pos[v]=point(i);
            }
            if(code<least){least=code;autos=1;}
            else if(code==least)++autos;
            return;
        }
        int choice=-1;
        for(int j=0;j<cells.length;++j)
            if(weight(cells.rows[j])>1 &&
               (choice<0 || weight(cells.rows[j])<weight(cells.rows[choice])))choice=j;
        for(Set z=cells.rows[choice];z;z&=z-1) {
            Cells sub=cells;
            for(int k=sub.length;k>choice;k--)sub.rows[k]=sub.rows[k-1];
            ++sub.length;
            sub.rows[choice]=z&-z;
            sub.rows[choice+1]^=sub.rows[choice];
            individualize(sub);
        }
    }
    void canonical() {
        // Diagonal entries of A^3 and A^4 from common-neighbour counts.
        U64 col[17]{};
        for(int i=0;i<17;i++) {
            for(int j=0;j<17;j++) {
                int z=weight(adj[i]&adj[j]);
                col[i]+=z*z;
                if(adj[i]&point(j))col[i]+=1024*z;
            }
        }
        Cells initial{};
        initial.split(universe,col);
        individualize(initial);
        test(autos && factorial(17)%autos==0,"orbit size");
    }
    void cut(Set s)const {
        test(weight(s)>=2 && weight(s)<=15,"trivial cut");
        int count=0;
        for(Set u=s;u;u&=u-1)count+=weight(adj[first(u)]&~s);
        test(count<=4,"invalid cut witness");
    }
};
struct Parser {
    const char* cur;
    const char* end;
    explicit Parser(const string& line):cur(line.data()),end(cur+line.size()){}
    int number(int low,int high) {
        int x=0;
        auto p=from_chars(cur,end,x);
        test(p.ec==errc{} && x>=low && x<=high,"bad integer");
        cur=p.ptr;
        if(cur<end){test(*cur==' ' && cur+1<end,"separator");++cur;}
        return x;
    }
};
struct Cover {
    U64 rows[34]{};
    bool done=false;
    // Each vector is in the 34 edge positions. Normalize by complementing
    // at the final edge, and use bit 33 on the right for the equation h(w)=1.
    void add(U64 z) {
        if(z>>33)z^=(U64(1)<<34)-1;
        z|=U64(1)<<33;
        while(z) {
            int k=__builtin_ctzll(z);
            if(k==33){done=true;return;}
            if(!rows[k]){rows[k]=z;return;}
            z^=rows[k];
        }
    }
};
// Each variable in the kernel is a linear form in three free bits.
// Values[p] is the truth table of p on the seven nonzero inputs.
Set values[8];
bool covers[256];
void prepare() {
    for(int p=0;p<8;p++)for(int i=1;i<8;i++)
        if(__builtin_parity(p&i))values[p]|=point(i);
    for(int i=0;i<256;i++) {
        covers[i]=true;
        for(int p=0;p<8;p++)if(!(i&~values[p]))covers[i]=false;
    }
}
void verifySet(const Graph17& g,Set s,Cover* c) {
    test(weight(s)==7,"set size");
    // All edges at one component of the seven vertices have a common
    // bit. Each edge entirely outside has its own bit.
    Set label[17]{};
    int vars=0;
    for(Set a=s;a;) {
        Set q=a&-a,block=q;
        while(q) {
            Set more=g.adj[first(q)]&a&~block;
            q=(q&(q-1))|more;block|=more;
        }
        for(Set z=block;z;z&=z-1)label[first(z)]=point(vars);
        ++vars;a^=block;
    }
    const int base=vars;
    Set group[17][4],length[17]{};
    int pivot[13]{};
    Set least=universe^s;
    // At least one linear dependence among the ten parity equations
    // is forced. We can therefore reject more than thirteen variables.
    for(Set a=least;a;a&=a-1) {
        int v=first(a);
        for(Set h=g.adj[v];h;h&=h-1) {
            int u=first(h);
            if(label[u])group[v][length[v]++]=label[u];
            else if(u>v) {
                test(vars<13,"too many variables");
                group[v][length[v]++]=group[u][length[u]++]=point(vars++);
            }
        }
    }
    test(vars==13,"variable count");
    // Normalize by setting variable zero to zero before imposing parity.
    pivot[0]=1;
    for(Set a=least;a;a&=a-1) {
        int v=first(a);Set* h=group[v];
        test(length[v]==4,"kernel incidences");
        int z=h[0]^h[1]^h[2]^h[3];
        while(z) {
            int k=31-__builtin_clz(unsigned(z));
            if(!pivot[k]){pivot[k]=z;break;}
            z^=pivot[k];
        }
    }
    Set truth[13];int free=0;
    for(int j=0;j<13;j++) {
        if(!pivot[j]) {
            test(free<3,"dependent coordinates");
            truth[j]=values[point(free++)];
        } else {
            truth[j]=0;
            for(Set z=pivot[j]^point(j);z;z&=z-1)truth[j]^=truth[first(z)];
        }
    }
    test(free==3,"kernel dimension");
    Set keys=0;
    for(Set a=least;a;a&=a-1) {
        Set* h=group[first(a)];
        Set x=truth[first(h[0])],y=truth[first(h[1])],z=truth[first(h[2])];
        Set zeros=254u&~((x^y)|(x^z));
        if(weight(zeros)==1)keys|=zeros;
    }
    if(!c){test(covers[keys],"missed common functional");return;}
    // Several sets may be needed. Convert to actual edge bits,
    // in increasing order of the smaller, then the larger endpoint.
    for(Set choices=keys;choices;choices&=choices-1) {
        Set k=choices&-choices;int next=base;
        U64 word=0;int e=0;
        for(int i=0;i<17;i++)for(Set a=g.adj[i]&~(point(i+1)-1);a;a&=a-1) {
            int j=first(a);
            int index=label[i]?first(label[i]):label[j]?first(label[j]):next++;
            if(truth[index]&k)word|=U64(1)<<e;
            ++e;
        }
        test(next==vars && e==34,"edge variables");
        c->add(word);
    }
}
// Every component of a transition word is traced, starting with its highest
// edge. Switchings use a reverse-order greedy spanning tree.
void explicitProof(const Graph17& g,Parser& p,Stats& stats) {
    int upper[34],lower[34],chord[18],star[17][4],count[17]{};
    int num=0;
    for(int j=1;j<17;j++)for(int i=0;i<j;i++)if(g.adj[i]&point(j)) {
        upper[num]=j;lower[num]=i;
        star[j][count[j]++]=star[i][count[i]++]=num++;
    }
    int groups[17];
    for(int i=0;i<17;i++)groups[i]=i;
    int c=0;
    for(int e=33;e>=0;e--) {
        int x=groups[upper[e]],y=groups[lower[e]];
        if(x==y) {
            test(c<18,"disconnected explicit case");
            chord[c++]=e;
        } else for(int& z:groups)if(z==x)z=y;
    }
    test(c==18,"chord count");
    int words=p.number(1,1000000);
    stats.words+=words;
    U64 todo[2048],pattern[64]{};
    for(U64& mask:todo)mask=~U64(0);
    for(int i=0;i<64;i++)for(int j=0;j<64;j++)
        if(__builtin_parity(i&j))pattern[i]|=U64(1)<<j;
    while(words--) {
        int code=p.number(0,129140162);
        int partner[17][34]{};
        for(int i=0;i<17;i++) {
            int t=code%3+1;code/=3;
            for(int j=0;j<4;j++)partner[i][star[i][j]]=star[i][j^t];
        }
        U64 available=(U64(1)<<34)-1;
        U64 uncovered[2048]{};
        while(available) {
            int e=63-__builtin_clzll(available);
            int start=upper[e],at=start,next=e;
            U64 used=0;Set seen=0;
            do {
                if(!(available&(U64(1)<<next)) || (seen&point(at)))throw runtime_error("not a cycle");
                used|=(U64(1)<<next);available^=(U64(1)<<next);seen|=point(at);
                test(at==upper[next] || at==lower[next],"incidence");
                at^=upper[next]^lower[next];
                next=partner[at][next];
            }while(next!=e);
            test(at==start,"open circuit");
            Set form=0;
            for(int j=0;j<17;j++)if(((used>>chord[j])^(used>>chord[17]))&1)
                form|=point(j);
            for(int h=0;h<2048;h++) {
                U64 bits=pattern[form&63];
                uncovered[h]|=__builtin_parity(h&(form>>6))?~bits:bits;
            }
        }
        for(int h=0;h<2048;h++)todo[h]&=uncovered[h];
    }
    for(U64 x:todo)test(!x,"signing class left without a witness");
}

void verify(Graph17& g,const string& line,Stats& s) {
    Parser p(line);
    int v=p.number(-131071,131071);
    if(v<0){g.cut(-v);++s.cuts;}
    else {
        Set q=1,seen=1;
        while(q) {
            Set more=g.adj[first(q)]&~seen;
            q=(q&(q-1))|more;seen|=more;
        }
        test(seen==universe,"disconnected");
        if(!v){explicitProof(g,p,s);++s.direct;}
        else if(v==1) {
            Cover c;
            int count=p.number(2,18);
            for(int i=0;i<count;i++)verifySet(g,p.number(1,131071),&c);
            test(c.done,"joint coverage");++s.several;
        } else {
            verifySet(g,v,nullptr);++s.single;
        }
    }
    test(p.cur==p.end,"extra proof field");
    g.canonical();++s.rows;
    s.mass+=factorial(17)/g.autos;
}
struct Record {
    U64 high,low,group,kind;
    Mass code()const{return (Mass(high)<<64)|low;}
};
void part(const char* proof,const char* name) {
    ifstream cert(proof);
    test(bool(cert),"missing proof file");
    vector<Record> sorted;
    string key,line;
    Stats s;
    while(getline(cin,key)) {
        test(bool(getline(cert,line)),"missing row");
        Stats before=s;
        Graph17 g(key);
        try {verify(g,line,s);}
        catch(...){cerr<<"at "<<s.rows<<' '<<key<<' '<<line<<'\n';throw;}
        U64 kind=s.single>before.single?0:s.several>before.several?1:
                 s.cuts>before.cuts?2:2+s.words-before.words;
        sorted.push_back({U64(g.least>>64),U64(g.least),g.autos,kind});
    }
    test(s.rows && cin.eof() && !getline(cert,line) && cert.eof(),"stream lengths");
    sort(sorted.begin(),sorted.end(),[](const Record& a,const Record& b) {
        return a.code()<b.code();
    });
    for(size_t i=1;i<sorted.size();i++)test(sorted[i-1].code()<sorted[i].code(),"duplicate class");
    ofstream out(name,ios::binary);
    out.write(reinterpret_cast<const char*>(sorted.data()),sorted.size()*sizeof(Record));
    out.close();test(bool(out),"output failure");
    s.print();
    cout<<"Part verified. The full mass and uniqueness require all parts.\n";
}
// Multiway merging keeps the proof reader's memory bounded. Only use
// the unmodified native outputs produced above in this very replay.
void merge(int n,char** files) {
    vector<ifstream> in(n);
    vector<Record> latest(n);
    using Entry=pair<Mass,int>;
    priority_queue<Entry,vector<Entry>,greater<Entry>> ready;
    auto more=[&](int i) {
        if(in[i].read(reinterpret_cast<char*>(&latest[i]),sizeof(Record))) {
            ready.emplace(latest[i].code(),i);
            return true;
        }
        test(in[i].eof() && !in[i].gcount(),"short merge input");
        return false;
    };
    for(int i=0;i<n;i++) {
        in[i].open(files[i],ios::binary);
        test(bool(in[i]) && more(i),"missing part");
    }
    Stats s;
    Mass last=0;
    while(!ready.empty()) {
        auto [code,i]=ready.top();ready.pop();
        test(!s.rows || last<code,"duplicate or unordered class");
        last=code;
        auto row=latest[i];
        test(row.group && factorial(17)%row.group==0,"intermediate orbit");
        s.mass+=factorial(17)/row.group;
        ++s.rows;
        if(!row.kind)++s.single;
        else if(row.kind==1)++s.several;
        else if(row.kind==2)++s.cuts;
        else {++s.direct;s.words+=row.kind-2;}
        more(i);
    }
    test(s.mass==labelled({0,0,0,0,17}),"wrong labelled mass");
    s.print();
}
int run(int argc,char**argv) {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    prepare();
    if(argc==4 && string(argv[1])=="--part")part(argv[2],argv[3]);
    else if(argc>=3 && string(argv[1])=="--merge")merge(argc-2,argv+2);
    else throw runtime_error("usage: odd-replay --part proof result < graphs | --merge results...");
    return 0;
}
} // namespace order17

int main(int argc,char**argv)try{
    return order17::run(argc,argv);
}catch(const exception& e){cerr<<"odd-replay: "<<e.what()<<endl;return 1;}
