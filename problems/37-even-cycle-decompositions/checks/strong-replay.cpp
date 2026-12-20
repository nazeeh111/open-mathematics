// Independent verification at order 16. This file uses only labelled degree
// counting and elementary integer helpers from the smaller catalogue reader.
#define CATALOGUE_LIBRARY
#include "catalogue.cpp"
#include <charconv>
#include <utility>

namespace order16 {
using U64=uint64_t;
constexpr Set universe=65535;
struct Stats {
    uint64_t records=0,bases=0,cuts=0,direct=0,words=0;
    Mass mass=0;
    void print()const {
        cout<<"order records labelled basis cut explicit words\n";
        cout<<"16 "<<records<<' '<<decimal(mass)<<' '<<bases<<' '<<cuts<<' '<<direct<<' '<<words<<'\n';
    }
};

// A label can be compared bytewise only after canonicalization. Use 120
// bits of a 128-bit unsigned integer for the strict lower triangle.
struct Graph16 {
    Set adj[16]{};
    Mass least=~Mass(0);
    U64 autos=0;
    explicit Graph16(const string& s) {
        if(s.size()<23 || s[0]!='O' || s[21]!=' ')throw runtime_error("order or length");
        int a=0,j=1;
        for(int p=1;p<=20;p++) {
            int z=int(s[p])-63;
            if(z<0 || z>=64)throw runtime_error("graph6");
            for(int digit=32;digit;digit>>=1) {
                if(z&digit){adj[a]|=point(j);adj[j]|=point(a);}
                if(++a==j){++j;a=0;}
            }
        }
        for(Set mask:adj)if(weight(mask)!=4)throw runtime_error("degree");
    }

    struct Cells {
        Set rows[16];
        int length=0;
        // Within a cell order the distinct colours increasingly.
        void split(Set members,const U64 (&col)[16]) {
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
        while(cells.length!=16) {
            // Neighbour counts are base-16 digits. A digit never exceeds 4.
            U64 col[16]{};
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
        if(cells.length==16) {
            Mass code=0;Set pos[16]{};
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
        U64 col[16]{};
        for(int i=0;i<16;i++) {
            for(int j=0;j<16;j++) {
                int z=weight(adj[i]&adj[j]);
                col[i]+=z*z;
                if(adj[i]&point(j))col[i]+=1024*z;
            }
        }
        Cells initial{};
        initial.split(universe,col);
        individualize(initial);
        require(autos && factorial(16)%autos==0,"orbit size");
    }
    void cut(Set s)const {
        require(weight(s)>=2 && weight(s)<=14,"trivial cut");
        int count=0;
        for(Set u=s;u;u&=u-1)count+=weight(adj[first(u)]&~s);
        require(count<=4,"invalid cut witness");
    }
    // Components of an induced forest. The sum of internal degrees
    // must be twice the order minus two in every component.
    int forest(Set s,Set* dest)const {
        int k=0;
        while(s) {
            Set q=s&-s,c=q;
            int twice=0;
            while(q) {
                Set a=adj[first(q)]&s;q&=q-1;
                twice+=weight(a);q|=a&~c;c|=a;
            }
            if(twice!=2*(weight(c)-1))throw runtime_error("cycle in proposed forest");
            dest[k++]=c;s^=c;
        }
        return k;
    }
    // The kernel criterion in the paper uses no tour, choice of pivot
    // edges or ordering of proposed vertex sets.
    void basis(Set s)const {
        if(weight(s)!=8)throw runtime_error("basis size");
        Set a[8],c[8];
        int k=forest(s,a);
        if(forest(universe^s,c)!=k)throw runtime_error("component counts");
        Set pivot[8]{};int rank=0;
        for(int i=0;i<k;i++) {
            Set row=0,tips=0;
            for(Set z=a[i];z;z&=z-1)tips^=adj[first(z)];
            for(int j=0;j<k;j++)if(__builtin_parity(tips&c[j]))row|=point(j);
            while(row && pivot[first(row)])row^=pivot[first(row)];
            if(row){pivot[first(row)]=row;++rank;}
        }
        if(rank+1!=k)throw runtime_error("singular incidence test");
        // Also check connectivity. This rules out using any disconnected
        // record as a proof for a connected graph.
        Set reached=1,q=1;
        while(q) {
            Set grow=adj[first(q)]&~reached;
            q=(q&(q-1))|grow;reached|=grow;
        }
        if(reached!=universe)throw runtime_error("disconnected basis");
    }
};

struct Parser {
    const char* pos;
    const char* end;
    explicit Parser(const string& line):pos(line.data()+21),end(line.data()+line.size()){}
    int number(int low,int high) {
        if(pos>=end || *pos!=' ')throw runtime_error("missing number");
        ++pos;int x=0;
        auto p=from_chars(pos,end,x);
        if(p.ec!=errc{} || x<low || x>high)throw runtime_error("bad integer");
        pos=p.ptr;return x;
    }
};

// Every component of a transition word is traced, starting with its highest
// edge. Switchings use a reverse-order greedy spanning tree.
void explicitProof(const Graph16& g,Parser& p,Stats& stats) {
    int upper[32],lower[32],chord[17],star[16][4],count[16]{};
    int num=0;
    for(int j=1;j<16;j++)for(int i=0;i<j;i++)if(g.adj[i]&point(j)) {
        upper[num]=j;lower[num]=i;
        star[j][count[j]++]=star[i][count[i]++]=num++;
    }
    int groups[16];
    for(int i=0;i<16;i++)groups[i]=i;
    int c=0;
    for(int e=31;e>=0;e--) {
        int x=groups[upper[e]],y=groups[lower[e]];
        if(x==y) {
            require(c<17,"disconnected explicit case");
            chord[c++]=e;
        } else for(int& z:groups)if(z==x)z=y;
    }
    require(c==17,"chord count");
    int words=p.number(1,1000000);
    stats.words+=words;
    U64 todo[1024],pattern[64]{};
    for(U64& mask:todo)mask=~U64(0);
    for(int i=0;i<64;i++)for(int j=0;j<64;j++)
        if(__builtin_parity(i&j))pattern[i]|=U64(1)<<j;
    while(words--) {
        int code=p.number(0,43046720);
        int partner[16][32]{};
        for(int i=0;i<16;i++) {
            int t=code%3+1;code/=3;
            for(int j=0;j<4;j++)partner[i][star[i][j]]=star[i][j^t];
        }
        Set available=~Set(0);
        U64 uncovered[1024]{};
        while(available) {
            int e=31-__builtin_clz(available);
            int start=upper[e],at=start,next=e;
            Set used=0,seen=0;
            do {
                if(!(available&point(next)) || (seen&point(at)))throw runtime_error("not a cycle");
                used|=point(next);available^=point(next);seen|=point(at);
                require(at==upper[next] || at==lower[next],"incidence");
                at^=upper[next]^lower[next];
                next=partner[at][next];
            }while(next!=e);
            require(at==start,"open circuit");
            Set form=0;
            for(int j=0;j<16;j++)if(((used>>chord[j])^(used>>chord[16]))&1)
                form|=point(j);
            for(int h=0;h<1024;h++) {
                U64 bits=pattern[form&63];
                uncovered[h]|=__builtin_parity(h&(form>>6))?~bits:bits;
            }
        }
        for(int h=0;h<1024;h++)todo[h]&=uncovered[h];
    }
    for(U64 x:todo)require(!x,"signing class left without a witness");
}

void readStream(Stats& stats,vector<Mass>& codes,ostream* cache) {
    string s;
    while(getline(cin,s)) {
        Graph16 g(s);Parser p(s);
        int label=p.number(-65535,65535);
        U64 words=stats.words;
        try {
            if(label>0){g.basis(Set(label));++stats.bases;}
            else if(label<0){g.cut(Set(-label));++stats.cuts;}
            else {explicitProof(g,p,stats);++stats.direct;}
            if(p.pos!=p.end)throw runtime_error("extra field");
            g.canonical();
        } catch(...) {cerr<<"on "<<s.substr(0,21)<<'\n';throw;}
        ++stats.records;
        stats.mass+=factorial(16)/g.autos;
        if(!cache)codes.push_back(g.least);
        else {
            // Optional internal handoff for segmented verification. A row
            // is written only after all mathematical checks on its input.
            U64 fields[]={U64(g.least>>64),U64(g.least),g.autos,
                          label>0?0:label<0?1:2+stats.words-words};
            cache->write(reinterpret_cast<const char*>(fields),sizeof(fields));
        }
    }
    require(cin.eof() && stats.records>0,"read failure");
}
void mergePart(const string& name,Stats& stats,vector<Mass>& codes) {
    ifstream in(name,ios::binary);
    require(bool(in),"cannot open intermediate stream");
    U64 fields[4];U64 start=stats.records;
    while(in.read(reinterpret_cast<char*>(fields),sizeof(fields))) {
        auto [a,b,group,kind]=fields;
        require(group>0 && factorial(16)%group==0,"intermediate orbit");
        ++stats.records;
        stats.mass+=factorial(16)/group;
        codes.push_back((Mass(a)<<64)|b);
        if(!kind)++stats.bases;
        else if(kind==1)++stats.cuts;
        else {++stats.direct;stats.words+=kind-2;}
    }
    require(in.eof() && !in.gcount() && stats.records>start,"incomplete intermediate stream");
}

int run(int argc,char** argv) {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Stats stats;vector<Mass> codes;
    if(argc==3 && string(argv[1])=="--part") {
        ofstream out(argv[2],ios::binary);
        require(bool(out),"cannot open intermediate output");
        readStream(stats,codes,&out);
        out.close();require(bool(out),"write failure");
        stats.print();
        cout<<"Individual rows only. Catalogue completeness still to be verified.\n";
        return 0;
    }
    codes.reserve(9000000);
    if(argc==1)readStream(stats,codes,nullptr);
    else {
        require(argc>=3 && string(argv[1])=="--merge",
                "usage: strong-replay [--part file | --merge parts...]");
        for(int i=2;i<argc;i++)mergePart(argv[i],stats,codes);
    }
    sort(codes.begin(),codes.end());
    require(adjacent_find(codes.begin(),codes.end())==codes.end(),"duplicate class");
    require(stats.mass==labelled({0,0,0,0,16}),"wrong labelled mass");
    stats.print();
    return 0;
}
} // namespace order16

int main(int argc,char** argv)try {
    return order16::run(argc,argv);
} catch(const exception& error) {
    cerr<<"strong-replay: "<<error.what()<<endl;
    return 1;
}
