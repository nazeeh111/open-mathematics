// Four slots. All certificate inequalities here use integer arithmetic.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128;
using V = vector<I>;
constexpr I U=1000000000LL;
constexpr int k=4, maxq=23, Q=90, last=Q*maxq;
inline void check(bool cond,const char* msg){
    if(!cond)throw runtime_error(msg);
}
inline I ceiling(W x,W y){return x<=0?I(x/y):I((x+y-1)/y);}
struct Table{
    V H;
    vector<int> hull;
    explicit Table(const char *s,int c):H(last+1){
        ifstream in(s);
        check(1<=c&&c<=200,"reward multiplier");
        for(int i=0;i<=last;i++){
            check(bool(in>>H[i])&&0<=H[i]&&H[i]<2*U,"reward entry");
            H[i]*=c;
            if(i)check(H[i]>=H[i-1],"decreasing H");
            while(hull.size()>=2){
                int j=hull.back(), l=hull[hull.size()-2];
                if((H[i]-H[j])*(j-l)<(H[j]-H[l])*(i-j))break;
                hull.pop_back();
            }
            hull.push_back(i);
        }
    }
    // max_{q=l/Q} 2KQ H[l] - l price.
    W select(I price,int K,int& pos) const{
        const I scale=2*K*Q;
        auto better=[&](int j){
            int r=hull[j+1],l=hull[j];
            return W(scale)*(H[r]-H[l])>W(r-l)*price;
        };
        while(pos+1<int(hull.size()) && better(pos))++pos;
        while(pos>0 && !better(pos-1))--pos;
        int t=hull[pos];
        return W(scale)*H[t]-W(t)*price;
    }
};
struct Grid{
    I K,G,R,width,len,c;
    Table table;
    V f,d,b,a;
    vector<int> p,r;
    I maxprice=0, minprice=0, total=0, maxex=0;
    Grid(I K,I G,I c,const char *file):K(K),G(G),R(4*G),width(2*R+1),len((k+1)*width),c(c),table(file,c),f(len),d(len),b(len),a(len),p(len),r(len){
        check(U%G==0&&1<=G&&G<=200&&1000<=K&&K<=50000,"mesh");
        for(int j=1;j<=k;++j)for(int t=0;t<width;++t)
            f[j*width+t]=max((t-R)*(U/G),-I(j)*U);
    }
    // For each vertex produce the least integral increment satisfying
    // the two inequalities for the slopes to its left and right.
    void bound(const V& x,V& v,I i){
        I time=K-2*max(I(0),i-1);
        for(int j=1;j<=k;j++){
            int start=j*width;
            for(int t=0;t<width;t++){
                int idx=start+t;
                I left=t?G*(x[idx]-x[idx-1]):0;
                I right=t+1<width?G*(x[idx+1]-x[idx]):U;
                I g=x[idx]-x[idx-width];
                check(left>=0&&right<=U&&right>=0&&left<=U,"slopes");
                check(g>=-10*U&&g<=1000*U,"price");
                maxprice=max(maxprice,g);minprice=min(minprice,g);
                I dleft=j==1||!t?0:G*(x[idx-width]-x[idx-width-1]);
                I dright=j==1?0:(t+1==width?U:G*(x[idx-width+1]-x[idx-width]));
                auto eval=[&](I w,int& pos){
                    I penalty=max(I(0),max((j+6)*(w-min(dleft,dright)),
                                         31*(max(dleft,dright)-w)));
                    return table.select(2*K*g-time*w-2*penalty,K,pos)+W(k-2*j)*w*K*Q;
                };
                W one=eval(left,p[idx]),two=eval(right,r[idx]);
                v[idx]=ceiling(max(one,two),2*K*K*Q);
                check(-10*U<=v[idx]&&v[idx]<=10*U,"increment");
            }
        }
    }
    void lift(){
        for(int j=1;j<=k;j++){
            int s=j*width;
            for(int t=s+1;t<s+width;t++)b[t]=max(b[t],b[t-1]);
            for(int t=s+width-2;t>=s;t--)b[t]=max(b[t],b[t+1]-U/G);
        }
    }
    void floor_forced(I i){
        I pay=(i*(table.H.back()+27*U)+K-1)/K;
        for(int j=i;j<=k;j++){
            for(int t=0;t<width;t++){
                int l=j*width+t;
                b[l]=max(b[l],max((t-R)*(U/G),-I(j)*U)+pay);
            }
        }
    }
    void advance(I i){
        bound(f,d,i);
        for(int l=width;l<len;l++)b[l]=f[l]+d[l];
        floor_forced(i+1);lift();
        for(int iter=0;;iter++){
            bound(b,a,i+1);
            I e=0;
            for(int l=width;l<len;l++)e=max(e,f[l]+a[l]-b[l]);
            if(e<=1||iter==4){
                // A common upward shift leaves interior slopes unchanged
                // and only increases the price against the zero row.
                check(e<=U,"residual");
                for(int l=width;l<len;l++){
                    b[l]+=e;
                    check(b[l]-f[l]>=d[l]&&b[l]-f[l]>=a[l],"endpoint");
                    check(b[l]>=-4*U&&b[l]<=1000*U,"value range");
                    check(b[l]-b[l-width]>=-2*U,"price floor");
                }
                total+=e;maxex=max(maxex,e);
                break;
            }
            for(int l=width;l<len;l++)b[l]=f[l]+max(d[l],a[l]);
            floor_forced(i+1);lift();
        }
        f.swap(b);
    }
    void go(){
        for(int i=0;i<K;i++){
            advance(i);
            if((i+1)%1000==0)cerr<<i+1<<" "<<(f[k*width+R])<<" extra "<<total<<"\n";
        }
        check(f[k*width+R]<59984012000LL,"initial value");
        check(G*(f[k*width+R+1]-f[k*width+R])<=305000000LL,"slope at zero");
        cout<<"first slope "<<G*(f[k*width+R+1]-f[k*width+R])<<" ";
        cout<<K<<" "<<G<<" "<<c<<" upper "<<f[k*width+R]<<" shift "<<f[k*width+R]-c*U<<" max residual "<<maxex<<" min price "<<minprice<<endl;
    }
};
int main(int argc,char **argv){
    try{
        check(argc==5,"upper H.txt K G c");
        int K=stoi(argv[2]),G=stoi(argv[3]),c=stoi(argv[4]);
        check(K==1800&&G==40&&c==60,"certificate mesh");
        Grid grid(K,G,c,argv[1]);grid.go();
        return 0;
    }catch(exception& e){cerr<<e.what()<<"\n";return 1;}
}
