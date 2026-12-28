// Second separation test. If at most five phases differ then one of
// the six blocks (word, residue mod 3) agrees in its entirety. Work
// modulo a separate additive constant on that block before comparing.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=unsigned long long;
struct Point{
    array<U,3> bits{};
    void add(int j,int d){
        bits[d]|=U(1)<<j;
    }
};
int main(){
    int n,k;
    cin>>n>>k;
    assert(n==55&&k==266655);
    string headers,p;
    int g,t,m;
    U pairs=0,checks=0;
    while(cin>>g>>t>>headers>>m){
        vector<Point> vec;
        array<vector<int>,6> groups;
        int slot[55];
        for(int i=0;i<55;i++){
            slot[i]=headers[i]-'0';groups[slot[i]].push_back(i);
        }
        vector<map<int,vector<int>>> table(6);
        for(int j=0;j<m;j++){
            int i0,i1;cin>>i0>>i1>>p;
            assert(p.size()==55);
            Point a{};
            for(int i=0;i<55;i++)a.add(i,p[i]-'0');
            for(int c=0;c<6;c++){
                assert(!groups[c].empty());
                int offset=p[groups[c][0]]-'0',key=0;
                for(int i:groups[c])key=3*key+(p[i]-'0'+3-offset)%3;
                table[c][key].push_back(j);
            }
            vec.push_back(a);
        }
        // Loop over unordered pairs including repetitions. Compare all shifts
        // of a single member, which is enough since opposite shifts are allowed.
        U translated[6]{};
        for(int c=0;c<6;c++)for(int i:groups[c])translated[c]|=1ULL<<i;
        U mat[27][3]{};
        for(int p0=0;p0<3;p0++)for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            int idx=9*p0+3*a+b;
            for(int c=0;c<6;c++){
                int d=(p0*(c%3)+(c<3?a:b))%3;
                mat[idx][d]|=translated[c];
            }
        }
        U all=(U(1)<<55)-1;
        for(int c=0;c<6;c++)for(auto& group:table[c]){
            auto& ids=group.second;
            for(int i:ids)for(int j:ids)if(i<=j){
                ++pairs;
                auto& a=vec[i].bits;auto& b=vec[j].bits;
                U ok[3]{};
                for(int r=0;r<3;r++)for(int s=0;s<3;s++)
                    ok[(s+3-r)%3]|=a[r]&b[s];
                int b0=groups[c][0];
                for(int idx=(i==j);idx<27;idx++){
                    U same=(mat[idx][0]&ok[0])|(mat[idx][1]&ok[1])|(mat[idx][2]&ok[2]);
                    if(!(same>>b0&1))continue;
                    ++checks;
                    assert(__builtin_popcountll(all^same)>5);
                }
            }
        }
    }
    cout<<"normalized "<<pairs<<" comparisons "<<checks<<"\n";
}
