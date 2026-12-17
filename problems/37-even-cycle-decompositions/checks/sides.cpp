// Audit the six-terminal catalogue by a double count of marked completions.
// The orbit stream comes directly from catalogue.cpp in the same verification.
#define CATALOGUE_LIBRARY
#include "catalogue.cpp"

bool twoConnected(const Graph& g) {
    Set all=point(g.n)-1;
    for(int removed=0;removed<g.n;++removed) {
        Set keep=all^point(removed);
        Set todo=keep&-keep,seen=todo;
        while(todo) {
            int v=first(todo); todo&=todo-1;
            Set more=g.adj[v]&keep&~seen;
            seen|=more; todo|=more;
        }
        if(seen!=keep) return false;
    }
    return true;
}

struct Deletions {
    Graph& g;
    bool atom;
    Set ends[30]{},incident[15]{};
    vector<Set> triangles;
    int ways=0;
    explicit Deletions(Graph& x,bool a):g(x),atom(a) {
        int m=0;
        for(int j=1;j<g.n;++j)
            for(int i=0;i<j;++i) if(g.adj[j]&point(i)) {
                ends[m]=point(i)|point(j);
                incident[i]|=point(m); incident[j]|=point(m);
                ++m;
            }
        for(int i=0;i<g.n;++i)
            for(int j=i+1;j<g.n;++j) if(g.adj[i]&point(j)) {
                for(Set z=(g.adj[i]&g.adj[j])&~(point(j+1)-1);z;z&=z-1) {
                    int k=first(z);
                    triangles.push_back((incident[i]&incident[j])|
                        (incident[i]&incident[k])|(incident[k]&incident[j]));
                }
            }
        if(triangles.size()<=9) visit(0,point(m)-1,3);
    }
    void change(Set chosen) {
        for(;chosen;chosen&=chosen-1) {
            Set pair=ends[first(chosen)];
            int i=first(pair),j=first(pair&(pair-1));
            g.adj[i]^=point(j);g.adj[j]^=point(i);
        }
    }
    void visit(Set chosen,Set possible,int left) {
        Set choices=possible;
        bool unrestricted=true;
        // A matching hitting a triangle picks exactly one of its three edges.
        for(Set t:triangles) if(!(t&chosen)) {
            if(!left) return;
            choices&=t; unrestricted=false; break;
        }
        if(!left) {
            if(atom) ++ways;
            else {
                change(chosen);
                ways+=twoConnected(g);
                change(chosen);
            }
            return;
        }
        for(;choices;choices&=choices-1) {
            int e=first(choices);
            Set p=ends[e];
            Set blocked=incident[first(p)]|incident[first(p&(p-1))];
            visit(chosen|point(e),(unrestricted?choices:possible)&~blocked,left-1);
        }
    }
};

int completions(const Graph& g,Set tips) {
    if(!tips) return 1;
    int i=first(tips),count=0; tips^=point(i);
    for(Set t=tips&~g.adj[i];t;t&=t-1)
        count+=completions(g,tips^(t&-t));
    return count;
}

// For a tight six-pole all proper non-singleton subsets have 4|S|-2e(S)>=6.
// Reject deficient graphs but include them in the marked mass comparison.
bool tight(const Graph& g) {
    int8_t size[1<<limit]{};
    for(Set a=1;a<point(g.n);++a) {
        Set b=a&(a-1);
        size[a]=size[b]+4-2*weight(g.adj[first(a)]&b);
        if(b && size[a]<6) return false;
    }
    return true;
}

int main(int argc,char**argv) try {
    require(argc==6,"usage: sides first-order last-order orbit-input fragments-input selected-output");
    int lo=stoi(argv[1]),hi=stoi(argv[2]);
    require(7<=lo && lo<=hi && hi<=limit,"order range");
    ifstream orbits(argv[3]),sides(argv[4]);ofstream out(argv[5]);
    require(orbits && sides && out,"file open");
    Mass expected[limit+1]{},mass[limit+1]{};
    int count[limit+1]{},selected[limit+1]{};
    string s;
    unsigned long long orbit;
    int primitive;
    while(orbits>>s>>orbit>>primitive) {
        Graph g(s);
        if(g.n<lo || g.n>hi)continue;
        require(orbit>0 && (primitive==0||primitive==1),"orbit format");
        expected[g.n]+=Mass(orbit)*Deletions(g,primitive).ways;
    }
    require(orbits.eof(),"orbit input");
    int last=0;set<string> seen;
    while(getline(sides,s)) {
        Graph g(s,true);
        require(lo<=g.n && g.n<=hi && g.n>=last,"order");
        if(last!=g.n) {seen.clear();last=g.n;}
        Set tips=0;
        for(int i=0;i<g.n;++i) {
            if(weight(g.adj[i])==3) tips|=point(i);
            for(Set t=g.adj[i];t;t&=t-1)
                require(!(g.adj[i]&g.adj[first(t)]),"triangle");
        }
        require(twoConnected(g),"not biconnected");
        g.search(g.colours());
        require(seen.insert(g.best).second,"duplicate side");
        Mass f=factorial(g.n);
        require(g.automorphisms && f%g.automorphisms==0,"fractional orbit");
        int multiple=completions(g,tips);
        require(multiple>0,"unextendable graph");
        ++count[g.n];
        mass[g.n]+=(f/g.automorphisms)*multiple;
        if(tight(g)) {out<<s<<'\n';++selected[g.n];}
    }
    out.close();
    require(sides.eof() && out,"file error");
    cout<<"order fragments labelled-completions tight"<<endl;
    for(int n=lo;n<=hi;++n) {
        cout<<n<<' '<<count[n]<<' '<<decimal(mass[n])<<' '<<selected[n]<<endl;
        require(mass[n]==expected[n],"marked completion mass mismatch at order "+
                to_string(n)+", expected "+decimal(expected[n]));
    }
    return 0;
} catch(const exception& ex) {
    cerr<<"sides: "<<ex.what()<<endl;
    return 1;
}
