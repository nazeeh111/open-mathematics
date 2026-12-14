// Exact Bellman bounds for adjacent cases with a bounded number of rejections.
#include "budget.hpp"
#include <string>
using namespace budget;
using std::cin;
using std::cout;
using std::endl;

int main(int argc,char** argv){
    need(argc==1||argc==3,"optional start and end row");
    int start=1,stop=100000;
    if(argc==3){start=std::stoi(argv[1]);stop=std::stoi(argv[2]);}
    need(1<=start&&start<=stop&&stop<=100000,"row endpoints");
    int j=0;
    cin>>std::ws;
    while(!cin.eof()){
        int k,K,m,M,R,span,stride,n;
        need(bool(cin>>k>>K>>m>>M>>R>>span>>stride>>n),"truncated input");
        need(++j<=100000&&n>=0&&n<=64,"row count");
        need(((k==0&&K==0)||(k>=1&&k<=K))&&K<=192000&&m>=2&&m<=M&&M<=6000,"group range");
        vector<Action> a(n+1);
        for(auto& x:a)need(bool(cin>>x.p>>x.fee),"price");
        cin>>std::ws;
        if(j<start||j>stop)continue;
        Group h=k?Group(k,K,m,M):Group(m,M);
        Menu t(h,a);
        I z=evaluate(h,t,R,span,stride);
        I diff=h.c-z-t.charge;
        I D=K?sqrtUp(hi(I(K)*M,K+M)):sqrtUp(M*S);
        need(W(diff)*1000>=D,"margin");
        cout<<j<<" "<<h.c<<" "<<z<<" "<<t.charge<<"\n";
        if(j%100==0)cout.flush();
    }
    need(j>=start,"empty range");
}
