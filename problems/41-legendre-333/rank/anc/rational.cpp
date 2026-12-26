#include "field37.hpp"

// Real weight-five direction B and weight-four labels on U,V.
// The transpose of (G+C)/2 on (U,V,B), reduced modulo two, gives
//  B U* + U B* + V B* + B B* = 1.  A nonconstant B of odd weight
// is invertible. The zeros of V on the support of B then give a small
// linear system in the positions still available to U.
static U statsA[12]{};
static int countA[16][16][16];
static void checkB(U b,int z){
    statsA[0]++;
    U r=normrep(b);
    int a=rval(prod(r,dec(r,36)));
    ensure(a);
    U inv0=wide(inv[a])^full;
    U t=prod(inv0,b),lambda=prod(t,b);
    ensure(prod(t,dec(b,36))==1);
    U base=t^b,zero=base&b,u=0,v=base;
    U row[37]{},uf[37],vf[37],knU[14],knV[14];int free=0;
    for(U h=b^full;h;h&=h-1){
        int j=__builtin_ctzll(h);
        U x=U(1)<<j,y=rot(lambda,37-j)^x,w=b&y;
        while(w){
            int i=__builtin_ctzll(w);
            if(!row[i]){
                row[i]=w;uf[i]=x;vf[i]=y;break;
            }
            w^=row[i];x^=uf[i];y^=vf[i];
        }
        if(!w){knU[free]=x;knV[free++]=y;}
    }
    statsA[1]=max(statsA[1],U(free));
    while(zero){
        int i=__builtin_ctzll(zero);
        if(!row[i])return;
        zero^=row[i];u^=uf[i];v^=vf[i];
    }
    statsA[2]++;
    for(int i=0;i<(1<<free);i++){
        if(i){int k=__builtin_ctz(i);u^=knU[k];v^=knV[k];}
        ensure(!((u|v)&b));statsA[3]++;
        if(wt(b|u|v)!=37-z || !(wt(u)&1) || (wt(v)&1))continue;
        statsA[4]++;
        int na=wt(u&~v),nb=wt(v&~u),nc=wt(u&v);
        if(!countA[na][nb][nc])continue;
        statsA[5]++;
        cout<<"mask "<<b<<" "<<u<<" "<<v<<"\n";
    }
}
struct Normal{
    int pos[37]{},log[37]{},h[37]{};
    int m,z,c,lower,upper;
    U seen=0,weighted=0;
    Normal(){
        for(int k=1,x=1;k<=36;k++,x=x*2%37){
            pos[k]=x;log[x]=k;
        }
    }
    void rec(int i,int per,int left,int s,U mask,int prefix){
        if(left<0||37-i<left)return;
        if(i==9 && (prefix<lower||prefix>=upper))return;
        if(!left&&s%37)return;
        if(left==1){
            int last=log[(37-s%37)%37];if(last<i)return;
        }
        if(i==37){
            if(36%per)return;
            seen++;weighted+=per;
            U x=mask|U(c);
            ensure(wt(x)==m);
            checkB(x^full,z);return;
        }
        int j=h[i-per];
        for(int v=j;v<2;v++){
            h[i]=v;
            rec(i+1,v==j?per:i,left-v,s+pos[i]*v,mask|(U(v)<<pos[i]),i<=8?2*prefix+v:prefix);
        }
    }
    void run(){
        for(c=0;c<=1;c++){
            U prev=seen,w=weighted;
            rec(1,1,m-c,0,0,0);
            cerr<<"center "<<c<<" "<<seen-prev<<" "<<weighted-w<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
};
int main(int argc,char** argv){
    ios::sync_with_stdio(false);init();ensure(argc==4);
    int a,b,c,n;
    while(cin>>a>>b>>c>>n){
        ensure((n==23&&a+b+c==13)||(n==27&&a+b+c==8));
        countA[a][b][c]=1;
    }
    ensure(cin.eof());
    Normal v;v.z=atoi(argv[1]);
    ensure(v.z==1||v.z==2);
    v.m=18-4*v.z;
    v.lower=atoi(argv[2]);v.upper=atoi(argv[3]);v.run();
    ensure(v.seen==statsA[0]);
    cout<<"total "<<v.z<<" "<<v.lower<<" "<<v.upper<<" "<<v.weighted;
    for(int i=0;i<6;i++)cout<<" "<<statsA[i];cout<<endl;
}
