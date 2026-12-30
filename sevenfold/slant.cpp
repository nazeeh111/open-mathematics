// Necessary test for oblique maps. Work in coordinates scaled by sqrt(D).
// The three input side lengths are coefficients of sqrt(D).
#include "box_grid.hpp"
#include <cstdint>
#include <cstdlib>
#include <string>
#include <numeric>
using namespace std;
struct Oblique {
    int n;
    vector<int> east;
    static int mod(int k,int b){return (k%b+b)%b;}
    int step(int i,int d)const{return rotateFrame(east[rotateFrame(i,d)],4-d);}
    Oblique(Vec s, int p,int q) {
        int D=p*p+q*q;
        check(p>0&&abs(q)<p&&D%2==1&&std::gcd(p,abs(q))==1,"invalid direction");
        // Here s is a triple of side coefficients. The lattice
        // directions p and q have been checked by the caller.
        const int64_t faces=2LL*D*D*(s[0]*s[1]+s[1]*s[2]+s[2]*s[0]);
        check(faces<=10000000,"refined grid too large");
        for(int& x:s)x*=D;
        Box little(s);
        n=little.n/D;
        vector<int> idx(little.n,-1),slot;
        for(int normal=0;normal<3;normal++)for(int side=0;side<2;side++){
            int w=s[(normal+1)%3],h=s[(normal+2)%3];
            for(int i=0;i<w;i++)for(int j=0;j<h;j++){
                // Coordinates in an outward frame. Quarter-turns preserve
                // the two odd congruences. Test only this one frame.
                int x=2*i+1,y=(side?1:-1)*(2*j+1);
                if(mod(p*x+q*y,2*D)!=D||mod(p*y-q*x,2*D)!=D)continue;
                int u=little.code(normal,side,i,j);
                idx[u]=slot.size();slot.push_back(u);
            }
        }
        check(slot.size()==n,"wrong count of sampled centers");
        vector<int> path;
        // Crossings of vertical and horizontal grid lines occur at
        // (2x+1)/(2p) and (2y+1)/(2|q|). Odd norm excludes ties.
        int x=0,y=0,Q=abs(q);
        while(x<p||y<Q){
            if(y==Q||(x<p&&(2*x+1)*Q<(2*y+1)*p)){
                path.push_back(0);x++;
            }else{
                check(x==p||(2*x+1)*Q!=(2*y+1)*p,"line through vertex");
                path.push_back(q>0?1:3);y++;
            }
        }
        east.resize(n*4);
        for(int i=0;i<n*4;i++){
            int t=slot[i/4]*4+i%4;
            for(int d:path)t=little.step(t,d);
            check(idx[t/4]>=0,"sampling lattice mismatch");
            east[i]=idx[t/4]*4+t%4;
        }
        for(int i=0;i<4*n;i++)check(step(step(i,0),2)==i,"non-reversible");
    }
};
struct Probe : Paper {
    int partial(const Oblique& box)const{
        vector<int> id(n,-1),seen(box.n,-1);
        int ok=0;
        for(int t=0;t<box.n*4;t++){
            seen[t/4]=t;id[0]=t;bool yes=true;
            for(auto e:program){
                int r=box.step(id[e.from],e.dir);
                if(e.first){
                    if(seen[r/4]==t){yes=false;break;}
                    seen[r/4]=t;id[e.to]=r;
                }else if(id[e.to]!=r){yes=false;break;}
            }
            if(yes)++ok;
        }
        return ok;
    }
};
int main(int argc,char**argv){
  try{
    Probe t;t.read(false);
    if(argc==4 && string(argv[1])=="--cube"){
        int p=stoi(argv[2]),q=stoi(argv[3]);
        check(0<q&&q<p&&p<=20,"bad control direction");
        for(int z:{q,-q})cout<<p<<" "<<z<<" "<<t.partial(Oblique({1,1,1},p,z))<<endl;
        return 0;
    }
    check(argc==1,"usage: slant [--cube p q] < half-sheet");
    check(t.n<=12000 && t.n%2==1,"requires an odd half-area at most 12000");
    // D divides the half-area. The minimal integral coefficient triple
    // (1,1,1) requires at least 3D. Exclude the grid case q=0.
    int total=0,live=0;
    for(int p=2;3*p*p<=t.n;p++)for(int q=1;q<p;q++){
        int D=p*p+q*q;
        if(t.n%D || std::gcd(p,q)!=1)continue;
        int m=t.n/D;
        for(int a=1;3*a*a<=m;a++)for(int b=a;b*(b+2*a)<=m;b++){
            if((m-a*b)%(a+b))continue;
            int c=(m-a*b)/(a+b);
            for(int z:{q,-q}){
                Oblique box({a,b,c},p,z);
                int count=t.partial(box);
                cout<<p<<" "<<z<<" "<<a<<" "<<b<<" "<<c<<" "<<count<<endl;
                total++;
                live+=count>0;
            }
        }
    }
    cout<<"Tested "<<total<<" oblique cases. Surviving cases "<<live<<"."<<endl;
  }catch(const exception& e){cerr<<"Rejected: "<<e.what()<<endl;return 1;}
}
