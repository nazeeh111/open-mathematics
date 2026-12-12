// Join the six-orbit halves of a possible second 111-compression.
// Every match is checked again using the actual 111 cyclic coordinates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using i64=int64_t;
using u64=uint64_t;
using Col=array<int,3>;
using Row=array<int,111>;
static const int odds[]={-3,-1,1,3};

struct Key {
    int u,v,n,z[3];
    Key operator+(const Key& b)const {
        return {u+b.u,v+b.v,n+b.n,{z[0]+b.z[0],z[1]+b.z[1],z[2]+b.z[2]}};
    }
};
struct Entry { u64 key; unsigned code; int next; };
struct Job {
    int id,k,a[12],y[12],p,r,w,v,e[12],mono;
    int loc[12],hi[13],lo[13];
    vector<Col> opt[12];
    Key val[12][12];
    Row target;
    vector<int> head;
    vector<Entry> items;
    long long left=0,right=0,hit=0,solutions=0;
    bool read(){
        if(!(cin>>id>>k))return false;
        for(int& t:a)cin>>t;
        for(int& t:y)cin>>t;
        cin>>p>>r>>w>>v;
        for(int& t:e)cin>>t;
        if(!cin)exit(3);
        return true;
    }
    static int count(const Col& c){return (abs(c[0])==3)+(abs(c[1])==3)+(abs(c[2])==3);}
    static int paf(const Row& b,int s) {
        int t=0;
        for(int i=0;i<111;++i)t+=b[i]*b[(i+s)%111];
        return t;
    }
    void init(){
        Row x{};
        int idx[37]={};
        for(int t=0,j=1;t<36;++t,j=j*2%37)idx[j]=t%4;
        mono=18;
        for(int t:a) mono-=3*(abs(t)==3);
        for(int i=0;i<111;++i)
            x[i]=i%37?a[(i%3)*4+idx[i%37]]:(i%3?-1:3);
        for(int s=0;s<111;++s)target[s]=(s?-6:662)-paf(x,s);
        for(int j=0;j<12;++j) {
            for(int b:odds)for(int c:odds)for(int d:odds)
                if(b+c+d==y[j])opt[j].push_back({b,c,d});
            if(opt[j].empty() || opt[j].size()>12)exit(4);
        }
        // Choose the partition by the product of the two list sizes.
        long long best=INT64_MAX;
        for(int mask=0;mask<4096;++mask)if(__builtin_popcount(mask)==6) {
            long long n=1,m=1;
            for(int j=0;j<12;++j)((mask>>j)&1?n:m)*=opt[j].size();
            if(n<=m && m<best){
                best=m;int l=0,h=6;
                for(int j=0;j<12;++j)loc[(mask>>j)&1?l++:h++]=j;
            }
        }
        int m=1;
        lo[12]=hi[12]=0;
        for(int i=11;i>=0;--i) {
            int j=loc[i],b=3,c=0;
            for(auto a0:opt[j]){b=min(b,count(a0));c=max(c,count(a0));}
            lo[i]=lo[i+1]+b;hi[i]=hi[i+1]+c;
            if(i<6)m*=static_cast<int>(opt[j].size());
        }
        int cap=1;while(cap<2*m)cap<<=1;
        head.resize(cap);items.reserve(m);
    }
    void check(unsigned b,unsigned c) {
        ++hit;
        Col x[12];
        for(int j=0;j<12;++j) x[loc[j]]=opt[loc[j]][((j<6?b:c)>>(4*(j%6)))&15];
        int idx[37]={};
        for(int k0=0,z=1;k0<36;++k0,z=z*2%37)idx[z]=k0%12;
        Row rr{};
        for(int i=0;i<111;++i)
            rr[i]=i%37?x[idx[i%37]][i%3]:(i%3==2?-1:1);
        if(accumulate(rr.begin(),rr.end(),0)!=1)return;
        for(int s=0;s<=55;++s)if(paf(rr,s)!=target[s])return;
        ++solutions;
        cout<<"match "<<id<<" "<<k;
        for(int t:rr)cout<<" "<<t;
        cout<<"\n";
    }
    u64 hash(Key a)const {
        u64 h=(a.u+50)*10000+(a.v+50)*100+a.n+32;
        for(int t:a.z)h=h*1000000007ULL+unsigned((t+p*7)%p);
        h^=h>>30;h*=0xbf58476d1ce4e5b9ULL;
        h^=h>>27;h*=0x94d049bb133111ebULL;
        return h^(h>>31);
    }
    template<bool second> void enumerate(int i,Key x,unsigned code) {
        if(i==(second?12:6)){
            u64 h=hash(x);
            int& j=head[h&(head.size()-1)];
            if(!second) {
                ++left;
                items.push_back({h,code,j});
                j=int(items.size())-1;
            } else {
                ++right;
                for(int t=j;t>=0;t=items[t].next)
                    if(items[t].key==h)check(items[t].code,code);
            }
            return;
        }
        int j=loc[i];
        for(unsigned d=0;d<opt[j].size();++d) {
            Key t=x+val[i][d];
            if(!second && (t.n+lo[i+1]>mono || t.n+hi[i+1]<mono))continue;
            enumerate<second>(i+1,t,code|(d<<(4*(i%6))));
        }
    }
    void run(){
        init();
        for(int mask:{0,1,3,7}) {
            // All rotations of y by 4 occur in this job family. Rotating both
            // sides of the test by 4 cycles the three bits of the mask.
            Key c={-4,-2,mono,{0,0,0}};
            for(int t=0;t<3;++t) {
                bool reverse=(mask>>t)&1;
                int z=reverse?v:w, sh=r+4*t+(reverse?6:0);
                c.z[t]=-(1+z)%p;
                for(int i=0;i<12;++i) {
                    int j=loc[i],sgn=i<6?1:-1;
                    for(unsigned d=0;d<opt[j].size();++d) {
                        const Col& x=opt[j][d];
                        Key& value=val[i][d];
                        value.u=sgn*x[0]; value.v=sgn*x[1]; value.n=sgn*count(x);
                        i64 f=(x[0]-x[2])/2 + i64(z)*((x[1]-x[2])/2);
                        value.z[t]=int(sgn*f*e[(j+sh)%12]%p);
                    }
                }
            }
            fill(head.begin(),head.end(),-1);
            items.clear();
            enumerate<false>(0,{},0);
            enumerate<true>(6,c,0);
        }
        cout<<"job "<<id<<" "<<k<<" "<<left<<" "<<right<<" "<<hit<<" "<<solutions<<endl;
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 1;
    int n=0;
    while(true) {
        Job j;
        if(!j.read())break;
        if(j.id!=atoi(argv[1]))continue;
        ++n;
        j.run();
    }
    return n?0:2;
}
