// Read a unit step polygon, then a chart count and rows A B u v.
// Verify the printed boundary as given, independently of the four templates.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = long long;
using V = array<I,3>;
void require(bool ok, const char *message) {
    if (!ok) throw runtime_error(message);
}
struct Grid {
    string path;
    map<I,vector<I>> cuts;
    I area=0;
    void read() {
        require(bool(cin >> path), "no path");
        set<pair<I,I>> seen;
        I x=0, y=0;
        for(char d : path) {
            require(seen.emplace(x,y).second, "outline has a repeated vertex");
            switch(d) {
                case 'E': x++; break;
                case 'W': x--; break;
                case 'N': cuts[y++].push_back(x); area+=x; break;
                case 'S': cuts[--y].push_back(x); area-=x; break;
                default: throw runtime_error("unknown step");
            }
        }
        require(!x && !y && area>0,"expected a counterclockwise simple loop");
        I tally=0;
        for(auto &[row,X] : cuts) {
            sort(X.begin(), X.end());
            require(X.size()%2==0, "odd scan line");
            for(size_t j=0; j<X.size(); j+=2){
                require(X[j]<X[j+1], "coincident edges");
                tally+=X[j+1]-X[j];
            }
        }
        require(tally==area, "wrong area");
        cout << "One disk, area " << area << ", perimeter " << path.size()
             << ", joins " << 2*area-I(path.size())/2 << endl;
    }
};

struct Box {
    I a,b,u,v;
    V dims;
    vector<bool> used;

    // A folded vertex is specified in ordinary 3D integer coordinates.
    V vertex(I x,I y) const {
        x=(x-u-1)%(2*a);
        y=(y-v-1)%(2*b);
        if(x<0)x+=2*a;
        if(y<0)y+=2*b;
        return {(x>=a)!=(y>=b), min(x,2*a-1-x), min(y,2*b-1-y)};
    }
    void accept(V p,V q,V r,V s) {
        int axis=-1;
        I e=0,f=0;
        V lo{};
        for(int i=0;i<3;i++) {
            require(p[i]+s[i]==q[i]+r[i], "not affine on square");
            if(p[i]==q[i] && p[i]==r[i]) {
                require(axis<0, "collapsed cell");
                axis=i;
            }
            e+=abs(q[i]-p[i]); f+=abs(r[i]-p[i]);
            lo[i]=min(p[i],s[i]);
            require(lo[i]>=0 && max(p[i],s[i])<=dims[i], "vertex outside solid");
        }
        require(axis>=0 && e==1 && f==1, "bad unit edges");
        require(lo[axis]==0 || lo[axis]==dims[axis], "interior cell");
        I index=0;
        for(int i=0;i<axis;i++)index+=2*dims[(i+1)%3]*dims[(i+2)%3];
        int j=(axis+1)%3,k=(axis+2)%3;
        index+=((lo[axis]?dims[j]:0)+lo[j])*dims[k]+lo[k];
        require(!used.at(index), "two cells have the same physical image");
        used[index]=true;
    }
    V replay(const Grid &g) {
        require(bool(cin>>a>>b>>u>>v), "incomplete chart");
        require(a>=2 && b>=2 && a<=g.area && b<=g.area && 2*(a*b-1)==g.area,"incorrect dimensions");
        dims={1,a-1,b-1};
        used.assign(g.area,false);
        for(auto &[row,X]:g.cuts)for(size_t k=0;k<X.size();k+=2){
            V p=vertex(X[k],row),r=vertex(X[k],row+1);
            for(I x=X[k];x<X[k+1];x++) {
                V q=vertex(x+1,row),s=vertex(x+1,row+1);
                accept(p,q,r,s);
                p=q;r=s;
            }
        }
        require(find(used.begin(),used.end(),false)==used.end(), "uncovered face");
        sort(dims.begin(),dims.end());
        cout<<dims[0]<<" x "<<dims[1]<<" x "<<dims[2]<<" passed"<<endl;
        return dims;
    }
};
int main(int argc,char**argv) {
    try {
        Grid paper; paper.read();
        int total=0;
        require(bool(cin>>total) && total>0 && total>=(argc>1?stoi(argv[1]):1),"too few charts");
        set<V> sizes;
        for(int i=0;i<total;i++){
            Box b;
            require(sizes.insert(b.replay(paper)).second,"duplicate target");
        }
        string trailing;
        require(!(cin>>trailing),"extra input");
        cout<<total<<" distinct boxes, all physical squares covered once."<<endl;
    }catch(const exception&e) {
        cerr<<"Rejected: "<<e.what()<<endl;
        return 1;
    }
}
