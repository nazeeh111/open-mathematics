// Check the six-tap shell restriction; see six-tap-primes.md.
// Output consists of coverage counts and raw phase classes surviving the odd-lift test.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Group = std::pair<int,int>;
class Search {
    int p, root;
    std::string shape;
    std::vector<int> inv, scales, phase;
    std::vector<std::array<int,2>> costs;
    std::set<std::vector<int>> survivors;
    std::uint64_t leaves=0;
    int mod(int x) const {x%=p; return x<0 ? x+p : x;}
    int positive(int x) const {int v=mod(x);return std::min(v,p-v);}
    static void unique(std::vector<int>& v) {
        std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
    }
    std::vector<int> extend(const std::vector<int>& previous,Group g) const {
        std::vector<int> out;
        for (int v:previous) {
            out.push_back(positive(v+g.first));out.push_back(positive(v-g.first));
            if(g.second>=0) {
                out.push_back(positive(v+g.second));out.push_back(positive(v-g.second));
            }
        }
        unique(out);return out;
    }
    std::vector<int> canonical(const std::vector<int>& coeffs) const {
        std::vector<int> best;
        for(int v:coeffs){
            std::vector<int> test;
            for(int c:coeffs)test.push_back(phase[mod(c*inv[v])]);
            std::sort(test.begin(),test.end());
            if(best.empty()||test<best)best=test;
        }
        return best;
    }
    bool survives(const std::vector<int>& coeffs) const {
        for(int scale:scales){
            int even=0,odd=p;
            for(int c:coeffs){
                auto cost=costs[mod(c*scale)];
                int e=std::min(even+cost[0],odd+cost[1]);
                int o=std::min(even+cost[1],odd+cost[0]);
                even=e;odd=o;
                if(std::min(even,odd)>=p)break;
            }
            if(odd<p)return false;
        }
        return true;
    }
    void check(const std::vector<Group>& groups) {
        std::vector<int> coeffs;
        for(size_t j=0;j<groups.size();++j){
            auto [x,y]=groups[j];
            if(shape[j]=='P'){coeffs.push_back(mod(x+y));coeffs.push_back(mod(x-y));}
            else coeffs.push_back(mod((shape[j]=='M'?1+root:2)*x));
        }
        if(std::find(coeffs.begin(),coeffs.end(),0)!=coeffs.end())
            throw std::logic_error("vanishing occupied tap");
        ++leaves;
        if(survives(coeffs))survivors.insert(canonical(coeffs));
    }
    void search(std::vector<Group>& groups,const std::vector<int>& prior) {
        size_t j=groups.size();
        if(j==shape.size()){check(groups);return;}
        char type=shape[j];
        for(int x:prior) {
            std::vector<int> free;
            if(type!='P'){
                if(!x)continue;
                free.push_back(-1);
            } else if(shape=="PPP" && j==2) {
                // Newly activated imaginary coordinate at d-r_2. All three
                // real shells already entered; the two earlier real shells
                // sum to a value represented in prior, up to sign.
                for(int a:prior) {
                    for(int sign:{1,-1}){
                        free.push_back(positive((a+sign*x)*inv[root]));
                        free.push_back(positive(a*inv[mod(root+sign)]));
                    }
                }
                unique(free);
            } else {
                for(int y=0;y<=p/2;++y)free.push_back(y);
            }
            for(int y:free) {
                if(type=='P' && x==y)continue;
                groups.emplace_back(x,y);
                if(j+1==shape.size())check(groups);
                else search(groups,extend(prior,groups.back()));
                groups.pop_back();
            }
        }
    }
public:
    Search(int prime,std::string order):p(prime),root(1),shape(order),inv(p),phase(p),costs(p,{p,p}){
        while((root*root+1)%p)++root;
        for(int j=1;j<p;++j){
            if(j==1)inv[j]=1;
            else inv[j]=mod(-(p/j)*inv[p%j]);
            phase[j]=std::min(positive(j),positive(root*j));
            if(phase[j]==j)scales.push_back(j);
        }
        for(int a=-int(std::sqrt(p));a*a<=p;++a)
            for(int b=-int(std::sqrt(p));b*b<=p;++b){
                int n=a*a+b*b;
                auto& v=costs[mod(a+root*b)][n%2];v=std::min(v,n);
            }
    }
    void run(){
        std::vector<Group> groups={{0,1}};search(groups,{0,1});
        std::cout<<"shape "<<p<<" "<<shape<<" "<<leaves<<" "<<survivors.size()<<"\n";
        for(const auto& w:survivors){std::cout<<"class "<<p<<" "<<shape;
            for(int c:w)std::cout<<" "<<c;std::cout<<"\n";}
    }
};
int main(int argc,char** argv){
 if(argc!=3)return 2;
 int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]);
 for(int p=std::max(lo,5);p<=std::min(1458,hi);++p){
    if(p%4!=1)continue;
    bool prime=true;for(int q=2;q*q<=p;++q)if(p%q==0)prime=false;
    if(!prime)continue;
    for(std::string s:{"PSSSS","PSSSM","PPSS","PSPS","PSSP","PPSM","PSPM","PPP"})
        Search(p,s).run();
    std::cout<<std::flush;
 }
}
