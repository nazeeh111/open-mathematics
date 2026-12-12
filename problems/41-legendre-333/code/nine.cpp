// One job per smaller order-three spectral value. No floating point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Word = array<int,9>;
using Key = array<int,4>;
using Count = int64_t;

struct Triple { int x,y,z,n; };
vector<Triple> triples(int s) {
    vector<Triple> out;
    for (int x=-23;x<=23;x+=2) for (int y=-23;y<=23;y+=2) {
        int z=s-x-y, n=x*x+y*y+z*z;
        if (n<=579) out.push_back({x,y,z,n});
    }
    sort(out.begin(),out.end(),[](auto a,auto b){return a.n<b.n;});
    return out;
}
Key paf(const Word& a) {
    Key c{};
    for(int j=1;j<=4;++j) for(int i=0;i<9;++i) c[j-1]+=a[i]*a[(i+j)%9];
    return c;
}
bool fixes(const Word& a,int h) {
    for(int i=1;i<9;++i) if (a[i]!=a[h*i%9]) return false;
    return true;
}
bool alphabet(const Word& a,int k) {
    // The 36/k nonzero orbits contribute 36 modulo 2k.
    for(int x:a) if ((x-36-1)%(2*k) && (x-36+1)%(2*k)) return false;
    return true;
}
struct Row {
    Key key;
    Word x;
    bool operator<(const Row& b) const {return key<b.key;}
};
static set<Word> short_profiles;
static int min_diff=99,min_sum=99;
static void distances(const Word& x,const Word& y){
    for(int s=0;s<9;++s)for(int d:{1,8}) {
        int diff=0,sum=0;
        for(int i=0;i<9;++i){
            int b=y[(s+d*i)%9];
            diff+=abs(x[i]-b);
            sum+=abs(x[i]+b);
        }
        min_diff=min(min_diff,diff/2);
        min_sum=min(min_sum,sum/2);
        for(int e:{1,-1})if((e==1?sum:diff)<=14){
            Word z,t,best;
            for(int i=0;i<9;++i)z[i]=(x[i]+e*y[(s+d*i)%9])/2;
            best=z;
            for(int k:{1,2,4,5,7,8})for(int r=0;r<9;++r){
                for(int i=0;i<9;++i)t[i]=z[(r+k*i)%9];
                best=min(best,t);
                if(e==-1){for(auto& j:t)j=-j;best=min(best,t);}
            }
            short_profiles.insert(best);
        }
    }
}
vector<Row> rows(int p,bool complement) {
    vector<Row> out;
    for(int a=-21;a<=21;a+=2) for(int b=-21;b<=21;b+=2) {
        int c=1-a-b;
        if (3*(a*a+b*b+c*c)!=2*p+1 || (b-c)%3 || b>c) continue;
        auto as=triples(a),bs=triples(b),cs=triples(c);
        for(auto u:as) for(auto v:bs) {
            if(u.n+v.n>582) break;
            for(auto w:cs) {
                if(u.n+v.n+w.n>585) break;
                if((b+2*c+3*(u.y+v.y+w.y)+6*(u.z+v.z+w.z))%9) continue;
                Word x={u.x,v.x,w.x,u.y,v.y,w.y,u.z,v.z,w.z};
                if(b==c && lexicographical_compare(x.rbegin(),x.rbegin()+8,x.begin()+1,x.end())) continue;
                Key k=paf(x);
                if(complement) for(int& t:k)t=-74-t;
                out.push_back({k,x});
            }
        }
    }
    sort(out.begin(),out.end());
    return out;
}
int main(int argc,char** argv) {
    if(argc!=2)return 1;
    int p=atoi(argv[1]);
    auto a=rows(p,false), b=rows(668-p,true);
    if(a.empty()||b.empty())return 2;
    cout<<"power "<<p<<" "<<668-p<<" rows "<<a.size()<<" "<<b.size()<<"\n";
    Count keys=0, kp=0, raw=0, pairs=0, fixed=0;
    Count alpha[10][3]={}, sym[3][3]={}, diag=0, d1=0;
    map<array<int,2>,Count> c3;
    int extreme=0;
    for(size_t i=0,j=0;i<a.size()&&j<b.size();) {
        if(a[i]<b[j]) {++i; continue;}
        if(b[j]<a[i]) {++j; continue;}
        ++keys;
        auto k=a[i].key;
        kp+=(k[0]==k[1]&&k[0]==k[3]);
        size_t ii=i,jj=j;
        while(ii<a.size()&&a[ii].key==k) ++ii;
        while(jj<b.size()&&b[jj].key==k) ++jj;
        for(size_t h=i;h<ii;++h) for(size_t l=j;l<jj;++l) {
            const auto& x=a[h].x; const auto& y=b[l].x;
            distances(x,y);
            bool rx=fixes(x,8), ry=fixes(y,8), tx=fixes(x,4),ty=fixes(y,4);
            ++pairs; raw+=81*(2-rx)*(2-ry); fixed+=tx&&ty;
            ++sym[rx+ry][tx+ty];
            for (int d:{3,4,6,9}) ++alpha[d][alphabet(x,d)+alphabet(y,d)];
            diag+=(tx&&ty&&((x[0]*x[3]*x[6])%3)&&((y[0]*y[3]*y[6])%3));
            int z=0,w=0;
            for(int r=0;r<9;++r) {
                z+=(x[r]-1)%4?-1:1; w+=(y[r]-1)%4?-1:1;
                extreme=max({extreme,abs(x[r]),abs(y[r])});
            }
            d1+=(z==1&&w==1);
            if(alphabet(x,3)&&alphabet(y,3)){
                z=w=0;
                for(int r=0;r<9;++r) {
                    z+=(x[r]-1)%6?-1:1; w+=(y[r]-1)%6?-1:1;
                }
                ++c3[{z,w}];
            }
        }
        i=ii; j=jj;
    }
    if((pairs+2*fixed)%3 || (keys+2*kp)%3)return 3;
    cout<<"spectra "<<keys<<" fixed "<<kp<<" orbits "<<(keys+2*kp)/3<<"\n"
        <<"oriented "<<raw<<" dihedral "<<pairs<<" fixed "<<fixed<<" orbits "<<(pairs+2*fixed)/3<<" max "<<extreme<<"\n"
        <<"reflection-filter "<<d1<<" diagonal-filter "<<diag<<"\n";
    for(int d:{3,4,6,9}) cout<<"alphabet "<<d<<" "<<alpha[d][0]<<" "<<alpha[d][1]<<" "<<alpha[d][2]<<"\n";
    for(int i=0;i<=2;++i) cout<<"reversals "<<i<<" "<<sym[i][0]<<" "<<sym[i][1]<<" "<<sym[i][2]<<"\n";
    for(auto const& v:c3) cout<<"center3 "<<v.first[0]<<" "<<v.first[1]<<" "<<v.second<<"\n";
    cout<<"minima "<<min_diff<<" "<<min_sum<<"\n";
    for(const auto& v:short_profiles){
        cout<<"short";
        for(int t:v)cout<<" "<<t;
        cout<<"\n";
    }
}
