// Affine calculations on 37 actual bits for the reflection cases.
// The skew support goes through every subset of the prescribed size.
// The support of D is normalized independently by least ordinary index.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
static constexpr U all=(U(1)<<37)-1;
#define check(b) do { if (!(b)) {cerr << "error at " << __LINE__ << endl; exit(2);} } while(false)
static int cnt(U u){return __builtin_popcountll(u);}
static U shift(U u,int k){
    return ((u<<k)|(u>>(37-k)))&all;
}
static U reverse37(U u){
    U r=0;
    while(u){
        int k=__builtin_ctzll(u);
        r|=U(1)<<((37-k)%37);
        u&=u-1;
    }
    return r;
}
struct System{
    U pivot[37]{},a[37],b[37];
    U ku[28],kv[28];
    int dim=0;
    bool clear(U& e,U& u,U& v,bool insert){
        while(e){
            int j=63-__builtin_clzll(e);
            if(!pivot[j]){
                if(insert){pivot[j]=e;a[j]=u;b[j]=v;}
                return false;
            }
            u^=a[j];v^=b[j];e^=pivot[j];
        }
        return true;
    }
    void add(U e,U u,U v){
        if(clear(e,u,v,true)){
            check(dim<28);
            ku[dim]=u;kv[dim]=v;dim++;
        }
    }
};

static U bit(int j){return U(1)<<j;}
static U conv(U p,U q){
    U s=0;
    for(;q;q&=q-1)s^=shift(p,__builtin_ctzll(q));
    return s;
}
static U both(U a){return a|reverse37(a);}
static int cor(U a,U b,int j){
    return 2*cnt(a&shift(a,j))+2*cnt(b&shift(b,j))-cnt((a|b)&shift(a|b,j));
}
static int key(U a,U b){
    int h=0;
    for(int j=1;j<=18;j++)h=3*h+(cor(a,b,j)+60)%3;
    return h;
}
static bool standard(U p){
    for(int i=2;i<=18;i++){
        U v=0;
        for(U a=p;a;a&=a-1){
            int j=__builtin_ctzll(a)*i%37;
            v|=bit(min(j,37-j));
        }
        if(v<p)return false;
    }
    return true;
}
static U stats[7]{};
static void check_solution(U a,U b,U plus,U minus,U support){
    U y=plus&support,neg=minus&support;
    if(cnt(y)-cnt(neg)!=2)return;
    U z=minus&~support,nz=plus&~support;
    check(cnt(z)-cnt(nz)==7);
    stats[5]++;
    int Y[37]{},Z[37]{};
    for(int i=0;i<37;i++){
        Y[i]=int((y>>i)&1)-int((neg>>i)&1);
        Z[i]=int((z>>i)&1)-int((nz>>i)&1);
    }
    for(int d=0;d<37;d++){
        int value=2*cor(a,b,d);
        for(int i=0;i<37;i++){
            int j=(i+d)%37;
            value+=10*(Y[i]*Y[j]+Z[i]*Z[j])-7*(Y[i]*Z[j]+Z[i]*Y[j]);
        }
        if(value!=(d?0:334))return;
    }
    stats[6]++;
}
static void restore(U a,U b,U up,U dn){
    stats[2]++;
    U d=up|dn;
    U rhs=1^conv(d,d)^conv(a|b,a|b);
    System s;
    for(U h=d&((bit(19)-1)^1);h;h&=h-1){
        U y=both(h&-h);
        s.add(conv(d^y,y),y,0);
    }
    U u=0,v=0,residual=rhs;
    if(!s.clear(residual,u,v,false))return;
    stats[3]++;
    for(int k=0;k<(1<<s.dim);k++){
        if(k)u^=s.ku[__builtin_ctz(k)];
        check(conv(u^d,u)==rhs&&!(u&~d));
        stats[4]++;
        check_solution(a,b,up,dn,u);
    }
}
struct Target{
    int key;
    U up,dn;
};
constexpr int width=729,buckets=531441;
static int start[buckets+1];
static void mixed(int m){
    check(m==27||m==29||m==31||m==33);
    vector<Target> R;
    for(U t=2;t<bit(19);t+=2){
        if(2*cnt(t)+1!=m||!standard(t))continue;
        for(U v=t;v;v=(v-1)&t){
            U p=both(v),q=both(t^v);
            int center=cnt(q)-cnt(p)-5;
            if(abs(center)!=1)continue;
            if(center>0)p|=1;
            else q|=1;
            int r=key(p,q);
            R.push_back({r,p,q});
            start[1+r/width]++;
        }
    }
    stats[0]=R.size();
    for(int j=0;j<buckets;j++)start[j+1]+=start[j];
    sort(R.begin(),R.end(),[](auto a,auto b){return a.key<b.key;});
    for(U t=2;t<bit(19);t+=2){
        if(2*cnt(t)!=167-5*m)continue;
        U high=bit(63-__builtin_clzll(t));
        for(U v=t;v&high;v=(v-1)&t){
            stats[1]++;
            U a=v|reverse37(t^v),b=reverse37(a);
            int r=key(a,b),i=r/width;
            for(int h=start[i];h<start[i+1];h++)
                if(R[h].key==r)restore(a,b,R[h].up,R[h].dn);
        }
    }
    cout<<"direct "<<m;
    for(U u:stats)cout<<" "<<u;
    cout<<endl;
}
static void inverse(){
    int count=0;
    for(U p=0;p<bit(19);p+=2){
        int a=2*cnt(p)+1;
        if(a<21||a==37)continue;
        U A=both(p)|1;
        System s;
        for(U w=p;w;w&=w-1){
            U v=both(w&-w);
            s.add(conv(A,v),v,0);
        }
        U rhs=A^1,x=1,y=0;
        if(!s.clear(rhs,x,y,false))continue;
        check(!s.dim&&conv(A,x)==1);
        int b=cnt(x),c=(a-b)/2,r=167-5*b-8*c;
        if((b==19||b==27)&&(c%2)&&r>=0&&r%8==0&&r<=4*(37-a)){
            cout<<"inverse "<<A<<" "<<x<<" "<<r/4<<"\n";
            count++;
        }
    }
    cout<<"total "<<count<<endl;
}
int main(int argc,char** argv){
    if(argc==1)inverse();
    else{check(argc==2);mixed(atoi(argv[1]));}
    cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
}
