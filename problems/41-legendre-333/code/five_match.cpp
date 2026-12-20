// Join profiles on the combined directed differences.
// Input paths name the 32 shards of the first type and then the other types.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int shift=20;
constexpr int bins=1<<shift;
static vector<U> keys;
static int begin_at[bins+1];
static int defect[6][3],cross[6][19];
static U matches;
static void init(){
    for(int h=0;h<6;h++){
        int n=0,w=0;
        for(int j=0;j<37;j++){
            int v=-3;
            if(h<2){
                if(!j)v=h?5:-1;
                if(j==2)v=-1;
            }else{
                if(j==0||j==1)v=h==j+3?-5:1;
                if(j==2)v=h==5?5:-1;
            }
            if(v==-3)n++;
            else defect[h][j]=(v+3)/2;
            w+=v;
        }
        assert(n==(h<2?35:34));
        assert((1-w)%6==0);
        for(int j=0;j<3;j++)for(int k=j+1;k<3;k++)
            cross[h][k-j]+=defect[h][j]*defect[h][k];
    }
}
static U signature(int h,U x){
    U m=h<2?((x&1)<<1)|((x&~U(1))<<2):x<<3;
    U D=0;
    for(int d=1;d<=18;d++){
        int v=9*__builtin_popcountll(m&((m>>d)|(m<<(37-d))))+cross[h][d];
        for(int j=0;j<3;j++)
            v+=3*defect[h][j]*int(((m>>(j+d))&1)+((m>>((37+j-d)%37))&1));
        int t=h<2?v:165-v;
        D=D*1000003+U(t+512);
    }
    return D;
}
static int slot(U x){return int(x>>(64-shift));}
static void scan(int h,bool add){
    U seen=0,s=0;
    for(int i=0;i<32;i++){
        string f;
        if(!getline(cin,f))abort();
        ifstream in(f);
        if(!in)abort();
        U x;
        int k=h<2?(h?17:18):(h==2?17:(h==5?16:18));
        while(in>>x){
            assert((x>>(h<2?30:29))==U(i^(i>>1)));
            assert(__builtin_popcountll(x)==k);
            U hash=signature(h,x);
            s+=hash;seen++;
            if(add)keys.push_back(hash);
            else{
                int l=slot(hash);
                if(binary_search(keys.begin()+begin_at[l],keys.begin()+begin_at[l+1],hash)){
                    cout<<"match "<<h<<" "<<x<<" "<<hash<<"\n";
                    matches++;
                }
            }
        }
        if(!in.eof())abort();
    }
    cout<<"scan "<<h<<" "<<seen<<" "<<s<<"\n";
}
int main(int argc,char**argv){
    assert(argc==2);
    int h=atoi(argv[1]);assert(h==0||h==1);
    init();keys.reserve(h?22000000:64000000);
    scan(h,true);
    sort(keys.begin(),keys.end());
    auto p=unique(keys.begin(),keys.end());keys.resize(p-keys.begin());
    for(U x:keys)begin_at[slot(x)+1]++;
    for(int j=0;j<bins;j++)begin_at[j+1]+=begin_at[j];
    cout<<"keys "<<keys.size()<<'\n';
    if(h)scan(2,false);
    else for(int k=3;k<6;k++)scan(k,false);
    cout<<"matches "<<matches<<"\n";
}
