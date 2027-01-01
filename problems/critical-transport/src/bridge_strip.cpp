#include "strip_columns.hpp"
static void solve(int h,int left,int length){
    bool finite=left>=0;
    fanin=partners=0;
    Basis e(h,0),o(h,1);
    Layer E(e),O(o);
    Vec pre(e.word.size()),work;
    const int A=finite?left:8*(h+1),burn=h+2,B=22*(h+1);
    pre[0]=1.;E.prior(pre,A);
    assert(pre[0]==1.);
    double rho=0.;
    if(!finite){
        auto after=pre;after[0]=0.;
        E.prior(after,A);
        assert(after[0]==0.);
        rho=majorant(after,pre);
    }
    auto edge=mark(e,o,pre);
    auto source=edge;
    for(int j=1;j+1<h;j+=2)O.gate(source,j);
    sane(source);
    double z0=0.;
    if(!(h&1)){
        z0=contract(source,closure(o,edge),work,finite);
        O.point(source,h-1);
        if(finite)cout<<h<<","<<left<<",0,"<<z0<<endl;
    }
    auto terminal=closure(o,source);
    const int skip=(h&1)?1:2;
    if(skip==2)O.column(source,1);
    double sum=z0,m2=0.,m4=0.;
    Vec anchor;
    for(int j=0;j<(finite?length:burn+B);j++){
        if(!finite&&j==burn)anchor=source;
        int t=2*j+skip;
        double value=contract(source,terminal,work,finite);
        if(finite)cout<<h<<","<<left<<","<<t<<","<<value<<endl;
        sum+=2*value;
        m2+=2*value*t*t;
        m4+=2*value*t*t*t*t;
        if(skip==1)O.repeat(source);
        else{O.column(source,0);O.column(source,1);}
    }
    if(!finite){
        double sigma=majorant(source,anchor);
        cerr<<h<<" states "<<e.word.size()<<" + "<<o.word.size()<<" tail factors "<<rho<<" "<<sigma<<endl;
        cout<<h<<","<<A<<","<<burn<<","<<B<<","<<o.word.size()<<","<<fanin<<","<<partners<<","
            <<rho<<","<<sigma<<","<<sum<<","<<m2<<","<<m4<<endl;
    }
}
int main(int argc,char**argv){
    if(argc!=3&&argc!=5)return 2;
    int a=stoi(argv[1]),b=stoi(argv[2]);
    if(!(a>0&&a<=b&&b<=16))return 2;
    cout<<setprecision(17);
    if(argc==5){
        cout<<"rows,left,t,value\n";
        int left=stoi(argv[3]),len=stoi(argv[4]);
        if(left<0||len<1||left>40||len>1000)return 2;
        for(int j=a;j<=b;j++)solve(j,left,len);
    }else{
        cout<<"rows,A,burn,block,oddstates,fan,partners,rho,sigma,sum,m2,m4\n";
        for(int j=a;j<=b;j++)solve(j,-1,0);
    }
}
