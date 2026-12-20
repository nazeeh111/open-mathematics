// Alternate verification through the ternary rows, independently of
// Eisenstein arithmetic. Two passes over basis vectors give the system.
#include <algorithm>
#include <array>
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;
using I=uint64_t;
using X=array<int,27>;
using Assignment=array<int,54>;
using Vec=array<I,3>;
using Word=array<Vec,2>;
int rings[2][37],co[2],axis[2][37],point[27][2],squares[9];
bool valid[37];
I positive[2],negative[2];
void require(bool b){if(!b){cerr<<"column verification error\n";exit(3);}}
int m3(int x){return (x%3+3)%3;}
void initialize(int m,int s){
    co[0]=-1+3*m;co[1]=1-co[0];
    for(int i=1;i<37;i++)valid[i*i%37]=true;
    int n=0;
    for(int d=18;d;d--)for(int r:{1,0}){
        int a=valid[d]?1:r?0:s;
        rings[r][d]=rings[r][37-d]=a;
        if(!a){axis[r][d]=axis[r][37-d]=-1;continue;}
        point[n][0]=r;point[n][1]=d;
        axis[r][d]=n;axis[r][37-d]=n+27;n++;
        (a==1?positive[r]:negative[r])|=(I(1)<<d)|(I(1)<<(37-d));
    }
    require(n==27);
    int z=1;
    for(int k=0;k<9;k++){
        squares[k]=min(z,37-z);
        z=4*z%37;
    }
}
int trits[2][3][37];
void values(const Assignment&a){
    for(int r:{0,1})for(int t=0;t<3;t++){
        trits[r][t][0]=t?0:co[r];
        for(int i=1;i<37;i++)if(rings[r][i]){
            int k=a[axis[r][i]];
            int c=m3(t-k);
            trits[r][t][i]=rings[r][i]*(c==2?-1:c);
        }
        else trits[r][t][i]=0;
    }
}
int lag(int d,int l){
    int b=0;
    for(int r=0;r<2;r++)for(int t=0;t<3;t++)for(int j=0;j<37;j++)
        b+=trits[r][t][j]*trits[r][(t+l)%3][(j+d)%37];
    return b;
}
bool canonical(int key,X& sums){
    int y=key;
    for(int k:squares){sums[axis[1][k]]=y%3;y/=3;}
    for(int e=1;e<37;e++)if(valid[e]){
        int b=0;
        for(int k=8;k>=0;k--){
            int i=squares[k]*e%37;
            b=3*b+sums[axis[1][min(i,37-i)]];
        }
        if(b<key)return false;
    }
    return true;
}
Assignment lift(const X&sum,const X&w){
    Assignment a{};
    for(int i=0;i<27;i++){a[i]=w[i];a[27+i]=m3(sum[i]-w[i]);}
    return a;
}
void complete(X&s){
    for(int d=18;d>0;d--){
        int i=axis[0][d],count=0,right=-1;
        for(int k=0;k<3;k++){
            s[i]=k;values(lift(s,X{}));
            if(lag(d,0)%3==0){count++;right=k;}
        }
        require(count==1);s[i]=right;
    }
}
using M=array<array<int,28>,18>;
M equations(const X&s){
    M z{};int b[18];
    for(int j=-1;j<27;j++){
        X v{};if(j>=0)v[j]=1;
        values(lift(s,v));
        for(int k=0;k<18;k++){
            int x=lag(k+1,0),y=lag(k+1,1);
            require(!(x%3)&&!(y%3));
            int t=m3((x-y)/3);
            if(j<0){b[k]=t;z[k][27]=m3(-t);}
            else z[k][j]=m3(t-b[k]);
        }
    }
    return z;
}
vector<X> solve(M a){
    vector<int> piv,free;
    for(int j=26;j>=0;j--){
        int k=piv.size(),i=k;
        while(i<18&&!a[i][j])i++;
        if(i==18){free.push_back(j);continue;}
        auto v=a[i];
        if(v[j]==2)for(auto&x:v)x=m3(-x);
        a[i]=a[k];a[k]=v;
        for(int h=0;h<18;h++)if(h!=k&&a[h][j]){
            int l=a[h][j];
            for(int t=0;t<28;t++)a[h][t]=m3(a[h][t]-l*v[t]);
        }
        piv.push_back(j);
    }
    for(int j=int(piv.size());j<18;j++)require(!a[j][27]);
    vector<X> sols(1);
    for(size_t i=0;i<piv.size();i++)sols[0][piv[i]]=a[i][27];
    for(int j:free){
        X w{};w[j]=1;
        for(size_t i=0;i<piv.size();i++)w[piv[i]]=m3(-a[i][j]);
        sols.push_back(w);
    }
    return sols;
}
Word bin(const Assignment&w){
    Word a{};
    for(int i=0;i<27;i++){
        auto r=point[i][0],j=point[i][1];
        a[r][w[i]]|=I(1)<<j;
        a[r][w[i+27]]|=I(1)<<(37-j);
    }
    return a;
}
Word add(const Word&a,const Word&b){
    Word v{};
    for(int r=0;r<2;r++)for(int t=0;t<3;t++)
        for(int u=0;u<3;u++)v[r][(t+u)%3]|=a[r][t]&b[r][u];
    return v;
}
vector<Word> half(const vector<X>&v,int first,int end,Word start){
    vector<Word> ret{start};
    for(int j=first;j<end;j++){
        Word w=bin(lift(X{},v[j]));
        int n=ret.size();
        ret.resize(3*n);
        for(int i=n;i<3*n;i++)ret[i]=add(ret[i-n],w);
    }
    return ret;
}
I rot(I x,int d){return (x>>d)|((x&((I(1)<<d)-1))<<(37-d));}
struct Digits{I a,b;};
inline int sign_at(Digits v,int j){return int((v.a>>j)&1)-int((v.b>>j)&1);}
struct WordRows{Digits a[2][3];};
WordRows masks(const Word&v){
    WordRows w{};
    for(int r:{0,1})for(int j=0;j<3;j++){
        I p=v[r][(j+2)%3],q=v[r][(j+1)%3];
        w.a[r][j]={(p&positive[r])|(q&negative[r]),(p&negative[r])|(q&positive[r])};
    }
    return w;
}
int score(const WordRows& v,int d,int k){
    int total=0;
    for(int r:{0,1}){
        auto& x=v.a[r];
        total+=co[r]*(sign_at(x[k],d)+sign_at(x[(3-k)%3],37-d));
        for(int t=0;t<3;t++){
            auto a=x[t],b=x[(t+k)%3];
            I u=rot(b.a,d),w=rot(b.b,d);
            total+=__builtin_popcountll((a.a&u)|(a.b&w))-__builtin_popcountll((a.a&w)|(a.b&u));
        }
    }
    return total;
}
I bins[28]{},ok[19]{};
int main(int argc,char**argv){
    require(argc==5);
    int m=atoi(argv[1]),s=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);
    require((m==0||m==1)&&abs(s)==1&&0<=lo&&lo<hi&&hi<=19683);
    initialize(m,s);
    for(int key=lo;key<hi;key++){
        X sum{};
        if(!canonical(key,sum))continue;
        complete(sum);
        auto basis=solve(equations(sum));
        int n=int(basis.size())-1;
        require(n>=9&&n<=13);
        ++bins[n];
        int mid=1+n/2;
        auto a=half(basis,1,mid,bin(lift(sum,basis[0])));
        auto b=half(basis,mid,n+1,bin(lift(X{},X{})));
        {
            auto u=masks(a[0]);
            values(lift(sum,basis[0]));
            for(int d=1;d<37;d++)for(int k=0;k<3;k++)
                require(score(u,d,k)==lag(d,k));
        }
        for(auto& u:a)for(auto& v:b){
            auto x=masks(add(u,v));
            ++ok[0];
            int d=1;
            while(d<=18&&!score(x,d,0)&&!score(x,d,1)){++ok[d];++d;}
            if(d==19){
                cout<<"alt "<<key;
                for(auto& z:x.a)for(auto h:z)cout<<" "<<h.a<<" "<<h.b;
                cout<<endl;
            }
        }
    }
    cout<<"cases "<<m<<" "<<s<<" "<<lo<<" "<<hi;
    for(int i=9;i<=13;i++)cout<<" "<<bins[i];
    for(I n:ok)cout<<" "<<n;
    cout<<endl;
}
