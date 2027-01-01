// Direct positive path sum on a horizontal honeycomb strip.
// Both endpoints are lower ports. Reflect the second exterior horizontally.
#include "strip_columns.hpp"
static void arches(int h){
    fanin=partners=0;
    Basis e(h,0),o(h,1);
    Layer E(e),O(o);
    Vec pre(e.word.size()),work;
    int A=8*(h+1),L=h+2,b=22*(h+1);
    pre[0]=1.;E.prior(pre,A);
    assert(pre[0]==1.);
    auto diff=pre;diff[0]=0.;
    E.prior(diff,A);
    assert(diff[0]==0.);
    double rho=majorant(diff,pre);
    auto source=mark(e,o,pre);
    for(int j=1;j+1<h;j+=2)O.gate(source,j);
    if(!(h&1))O.point(source,h-1);
    auto terminal=closure(o,source,false);
    O.column(source,1);
    Vec anchor;
    double sum=0.,arch=0.;
    for(int j=0;j<L+b;j++){
        if(j==L)anchor=source;
        double a=contract(source,terminal,work,false);
        sum+=(j+1)*a;
        arch+=a;
        O.column(source,0);O.column(source,1);
    }
    double sigma=majorant(source,anchor);
    cout<<h<<","<<A<<","<<L<<","<<b<<","<<o.word.size()<<","<<fanin<<","<<partners<<","
        <<rho<<","<<sigma<<","<<arch<<","<<sum<<endl;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int last=stoi(argv[1]);if(last<1||last>16)return 2;
    cout<<setprecision(17)<<"rows,A,burn,block,oddstates,fan,partners,rho,sigma,return_mass,moment\n";
    for(int i=1;i<=last;i++)arches(i);
}
