// Exact necessary real Fourier screen for one row invariant separately
// under reflection of the 9-coordinate and H_h in F_37. Input: the integer
// enclosures from cosines.py. The final coordinate is handled with bit sets.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
static constexpr int dim=45, radius=1100;
static constexpr int scale=1000000;
struct Word {
    int center,bits;
    array<int,dim> v;
    array<short,dim> q;
};
struct Mask {U low,high;};
static Mask allowed[dim][2*radius+1];
static int bound,C[333],h,m,number,ind[37];
static int t0[dim],t1[dim];
static int value(const Word& w,int j){
    return j?(((w.bits>>ind[j])&1)?1:-1):w.center;
}
static vector<Word> words(int r,int total){
    vector<Word> list;
    for(int z=0;z<(1<<m);++z){
        int c=total-h*(2*__builtin_popcount(unsigned(z))-m);
        if(abs(c)!=1)continue;
        if(!r){
            int rot=z;
            for(int j=1;j<m;++j){
                rot=((rot<<1)&((1<<m)-1))+(rot>>(m-1));
                if(rot<z)break;
            }
            if(rot<z)continue;
        }
        Word w{c,z,{},{}};
        for(int k=0;k<number;++k){
            int a=0;
            for(int j=0;j<37;++j){
                int y=(9*j*t1[k])%333, u=(37*t0[k]*r)%333;
                a+=value(w,j)*(C[(y+u)%333]+(r?C[(y+333-u)%333]:0));
            }
            w.v[k]=a;
            w.q[k]=short((4*a+scale/2+400*scale)/scale-400);
        }
        list.push_back(w);
    }
    return list;
}
static void need(bool ok){if(!ok){cerr<<"invalid screen inputs\n";exit(2);}}
int main(int argc,char** argv){
    if(argc!=7)return 1;
    h=atoi(argv[1]);need(h==4||h==6);
    m=36/h;
    cin>>bound;for(int& v:C)cin>>v;
    need(cin&&bound==25846028);
    for(int v:C)need(v>=-scale&&v<=scale);
    for(int i=0,j=1;i<36;++i,j=j*2%37)ind[j]=i%m;
    // Frequencies (s,k) on the two factors, one per orbit. Test strong
    // restrictions first. Nothing depends on this order.
    for(int s:{0,1,3,2,4})for(int i=0,j=1;i<m;++i,j=2*j%37){
        t0[number]=s;t1[number]=j;++number;
    }
    auto f=words(0,atoi(argv[2])),g=words(1,atoi(argv[3])),
         u=words(2,atoi(argv[4])),v=words(3,atoi(argv[5])),z=words(4,atoi(argv[6]));
    need(!f.empty()&&!g.empty()&&!u.empty()&&!v.empty()&&z.size()<=128&&!z.empty());
    // The first four rounded contributions have absolute sum <= 1040.
    // If a frequency is admissible, the five nearest-quarter integers
    // have absolute sum <= floor(4*bound/10^6 + 5/2) = 105.
    for(int k=0;k<number;++k)for(int j=0;j<int(z.size());++j){
        for(int b=-105;b<=105;++b){
            Mask& a=allowed[k][radius+b-z[j].q[k]];
            (j>=64?a.high:a.low)|=U(1)<<(j%64);
        }
    }
    U coarse=0,remain=0;
    for(auto& a:f)for(auto& b:g)for(auto& c:u){
        int off[dim];
        for(int k=0;k<number;++k)off[k]=radius+a.q[k]+b.q[k]+c.q[k];
        for(auto& d:v){
            Mask cut={~U(0),~U(0)};
            for(int k=0;k<number;++k){
                Mask x=allowed[k][off[k]+d.q[k]];
                cut.low&=x.low;cut.high&=x.high;
                if(!(cut.low|cut.high))break;
            }
            if(!(cut.low|cut.high))continue;
            for(int part=0;part<2;++part){
                U y=part?cut.high:cut.low;
                while(y){
                    int j=part*64+__builtin_ctzll(y);
                    y&=y-1;
                    ++coarse;
                    auto& e=z[j];
                    int k=0;
                    while(k<number&&abs(a.v[k]+b.v[k]+c.v[k]+d.v[k]+e.v[k])<=bound)++k;
                    if(k==number){
                        ++remain;
                        cout<<"possible "<<a.bits<<" "<<b.bits<<" "<<c.bits<<" "<<d.bits<<" "<<e.bits<<"\n";
                    }
                }
            }
        }
    }
    for(int i=1;i<7;++i)cout<<argv[i]<<" ";
    cout<<"all "<<f.size()*g.size()*u.size()*v.size()*z.size()
        <<" quarter "<<coarse<<" remaining "<<remain<<"\n";
}
