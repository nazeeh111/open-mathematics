// Form the three catalogues of pairs from normalized negative supports.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using Spectrum=array<signed char,18>;
using Duet=array<U,2>;
constexpr U J=(U(1)<<37)-1;
int P[37];
static void need(bool q){if(!q)abort();}
int size37(U x){return __builtin_popcountll(x);}
U times(U x,int k){
    U z=0;
    for(;x;x&=x-1)z|=U(1)<<((__builtin_ctzll(x)*k)%37);
    return z;
}
U revmin(U x){return min(x,times(x,36));}
int overlap(U x,int s){return size37(x&((x>>s)|(x<<(37-s))));}
int mom(U x,int j){
    int v=0;
    for(int i=0;i<37;i++)if(x>>i&1){
        int z=1;for(int t=0;t<j;t++)z=z*i%37;
        v+=z;
    }
    return (37-2*v%37)%37;
}
Spectrum spec(U x){
    Spectrum s{};
    for(int i=0;i<18;i++)s[i]=overlap(x,P[i]);
    return s;
}
Spectrum cmpl(Spectrum y,int lambda){
    for(auto&c:y)c=lambda-c;
    return y;
}
Spectrum least(Spectrum s){
    Spectrum t=s;
    for(int i=1;i<18;i++){rotate(t.begin(),t.begin()+1,t.end());s=min(s,t);}
    return s;
}
struct Memory{
   map<Spectrum,vector<U>> groups;
   void take(U x,int lambda){
       Spectrum v=spec(x);
       groups[least(lambda<0?v:cmpl(v,lambda))].push_back(x);
   }
};
static Duet canon(U a,U b,bool swapOK){
    Duet s{J,J};
    for(int i=0;i<18;i++){
        U u=revmin(times(a,P[i])),v=revmin(times(b,P[i]));
        if(swapOK&&v<u)swap(v,u);
        s=min(s,Duet{u,v});
    }
    return s;
}
static void join(vector<U>& left,vector<U>& right,int lambda,int which){
    Memory a,b;
    for(U x:left)a.take(x,-1);
    for(U y:right)b.take(y,lambda);
    set<Duet> pairs;
    int check=0;
    for(auto& [c,us]:a.groups){
        auto f=b.groups.find(c);
        if(f==b.groups.end())continue;
        for(U x:us)for(U y:f->second){
            check++;
            auto u=spec(x),v=cmpl(spec(y),lambda);
            bool hit=false;
            for(int i=0;i<18;i++){
                if(u==v){
                    U z=times(y,P[i]);
                    for(int s=1;s<37;s++)need(overlap(x,s)+overlap(z,s)==lambda);
                    pairs.insert(canon(x,z,which==0));
                    hit=true;
                }
                rotate(v.begin(),v.end()-1,v.end());
            }
            need(hit);
        }
    }
    cout<<"catalogue "<<which<<" "<<pairs.size()<<endl;
    map<int,int> first,first2;int h3=0;
    U labels=0;
    for(auto [x,y]:pairs){
        cout<<x<<" "<<y<<"\n";
        int j=2;
        while(!mom(x,j)&&!mom(y,j)){j++;need(j<37);}
        first[j]++;
        first2[mom(x,2)]++;
        h3+=times(x,10)==x&&times(y,10)==y;
        set<Duet> pack;
        for(int i=0;i<18;i++){
            U u=revmin(times(x,P[i])),v=revmin(times(y,P[i]));
            pack.insert({u,v});
            if(!which)pack.insert({v,u});
        }
        labels+=pack.size();
    }
    cerr<<"type "<<which<<" linked "<<check<<" total "<<pairs.size()<<" partial "<<labels
        <<" H3 "<<h3<<" first";
    for(auto [i,n]:first)cerr<<" "<<i<<":"<<n;
    cerr<<endl;
}
int main(int argc,char**argv){
    need(argc==2);
    for(int i=0,j=1;i<37;i++,j=j*2%37)P[i]=j;
    vector<U> rows[19];
    for(int k=0;k<2048;k+=64){
        ifstream in(string(argv[1])+"/"+to_string(k)+".dat",ios::binary);
        need(in.good());
        unsigned char b[5];
        while(in.read((char*)b,5)){
            U x=0;
            for(int j=0;j<5;j++)x|=U(b[j])<<(8*j);
            need(x<=J&&mom(x,1)==0);
            int h=size37(x);need(h==12||h==13||h==16||h==18);
            rows[h].push_back(x);
        }
        need(in.eof()&&in.gcount()==0);
    }
    join(rows[18],rows[18],17,0);
    join(rows[16],rows[13],11,1);
    join(rows[13],rows[12],8,2);
}
