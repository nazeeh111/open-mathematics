#include "oblique.hpp"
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
