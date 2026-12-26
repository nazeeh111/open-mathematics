#include "field37.hpp"

// The cases where inversion in the 37-cycle is a specified reflection.
static U support(int h){
    U a=0;
    int j=1;
    for(int i=0;i<18;i++,j=2*j%37)if(h>>i&1)a|=U(1)<<j;
    return a;
}
static int place[18];
static int code(U a,U b){ // the signed autocorrelation reduced modulo three
    int r=0;
    for(int i=0;i<18;i++){
        U p=rot(a,place[i]),q=rot(b,place[i]);
        int v=wt((p&a)|(q&b))-wt((p&b)|(q&a));
        r=3*r+(v+60)%3;
    }
    return r;
}
static bool least(V a){
    for(int i=1;i<18;i++)if((((a<<i)|(a>>(18-i)))&L)<a)return false;
    return true;
}
static bool test(U up,U down,U pr){
    U b=pr&(up|down),c=(up|down)^b;
    if(wt(b&up)-wt(b&down)!=2)return false;
    ensure(wt(c&down)-wt(c&up)==7);
    return true;
}
static void exact(U x,U up,U down,U b){
    int a[37],d[37],w[37];
    for(int i=0;i<37;i++){
        a[i]=int((x>>i)&1)-int((x>>((37-i)%37))&1);
        d[i]=int((up>>i)&1)-int((down>>i)&1);
        w[i]=d[i]*((b>>i&1)?1:-1);
    }
    for(int k=0;k<=18;k++){
        int u=0;
        for(int j=0;j<37;j++){
            int l=(j+k)%37;
            u+=4*a[j]*a[l]+3*w[j]*w[l]+17*d[j]*d[l];
        }
        if(k==0)ensure(u==668);
        if(u!=(k?0:668))return;
    }
    cout<<"hit "<<x<<" "<<up<<" "<<down<<" "<<b<<endl;
}
static void main11(int m){
    int k=(m-1)/2,n=(167-5*m)/2;
    struct Entry{
        int u;U plus,minus;
    };
    vector<Entry> targets;
    U counters[9]{};
    for(V w=1;w<K;w++)if(wt(w)==k&&least(w)){
        int center=(k%2?1:-1);
        int goal=(k+(-5-center)/2)/2;
        U q=support(w),s=q|dec(q,36)|1;
        for(U v=q;v;v=(v-1)&q)if(wt(v)==goal){
            U p=v|dec(v,36)|U(center==1),b=p^s;
            ensure(wt(p)-wt(b)==-5);
            targets.push_back({code(p,b),p,b});
        }
    }
    sort(targets.begin(),targets.end(),[](auto a,auto b){return a.u<b.u;});
    counters[0]=targets.size();
    constexpr int H=129140163; // 3^17
    for(V w=1;w<K;w++)if(wt(w)==n&&least(w)){
        U q=support(w);
        // Independent negation of the skew word interchanges the two halves.
        U first=q&-q,other=q^first,v=other;
        for(;;){
            U x=(v|first)|dec(other^v,36),y=dec(x,36);
            ensure(wt(x)==n&&!(x&y));
            counters[1]++;
            int t=code(x,y),power=1;
            for(int j=0;j<18;j++,power=19*power%37,t=(t%H)*3+t/H){
                auto it=lower_bound(targets.begin(),targets.end(),t,[](const Entry& a,int k){return a.u<k;});
                if(it==targets.end()||it->u!=t)continue;
                U a=dec(x,power),b=dec(a,36);
                ensure(code(a,b)==t);
                for(;it!=targets.end()&&it->u==t;it++){
                    counters[2]++;
                    U D=it->plus|it->minus;
                    int g=rval(normrep(D)),h=rval(a|b);
                    ensure(g!=0);
                    int root=half[mul(unit^mul(g,g)^mul(h,h),inv[mul(g,g)])];
                    if(root<0)continue;
                    counters[3]++;
                    for(int candidate:{root,root^unit}){
                        U z=wide(mul(g,candidate));
                        if(z&~D)continue;
                        counters[4]++;
                        if(!test(it->plus,it->minus,z))continue;
                        counters[5]++;
                        exact(a,it->plus,it->minus,z);
                    }
                }
            }
            if(!v)break;
            v=(v-1)&other;
        }
    }
    cout<<"eleven "<<m;for(int i=0;i<6;i++)cout<<" "<<counters[i];cout<<endl;
}
static void inverseCase(){
    U ct=0;
    for(int x=1;x<K;x++){
        U A=wide(x)^full,B=wide(inv[x])^full;
        if(B&~A)continue;
        int a=wt(A),b=wt(B);
        if(b!=19&&b!=27)continue;
        int c=(a-b)/2;
        if(!(c&1))continue;
        int rest=37-a;
        int free=167-5*b-8*c;
        if(free<0||free%8||free/4>rest)continue;
        ensure(prod(A,B)==1);
        cout<<"inverse "<<A<<" "<<B<<" "<<free/4<<'\n';ct++;
    }
    cout<<"total "<<ct<<endl;
}
int main(int argc,char**argv){
    init();int j=1;for(int& v:place){v=j;j=j*2%37;}
    if(argc==1)inverseCase();
    for(int i=1;i<argc;i++){
        auto t=clock();main11(atoi(argv[i]));
        cerr<<argv[i]<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
}
