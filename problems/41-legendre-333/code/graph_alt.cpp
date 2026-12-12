// Independent check of graph6.cpp. Derive every matrix by probing the
// actual binary autocorrelations. Perform the last elimination by rows.
// Phase coordinates: (a_+ + a_-, a_0) and d = a_+ - a_-.
// The gauge is at the last mixed site of the two equal margins.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
using Mat=vector<V>;
using Word=array<U,9>;
static int f(int t){return (t%3+3)%3;}
static void require(bool x){if(!x){cerr<<"graph verification failed\n";abort();}}
static int size0,size1;
static V site,zsite;
static int p[37],q[37],idx[37],idy[37];
static constexpr U mask=(1ULL<<37)-1;
static int pop(U x){return __builtin_popcountll(x);}
static int total(const Word& w,int i){return 37-2*pop(w[i]);}
static int corr(const Word& w,int h,int d){
    int x=0;
    for(int i=0;i<9;i++){
        U y=w[(i+h)%9];
        x+=pop(w[i]^(((y>>d)|(y<<(37-d)))&mask));
    }
    return 333-2*x;
}
static Word signs(const V& a,const V& d){
    Word w{};
    for(int r=0;r<=8;r++)for(int j=0;j<37;j++){
        int t=r%3==2?-1:r%3;
        int v=t==0?p[j]:q[j];
        if(abs(v)==1){
            int k=t==0?a[size1+idy[j]]:f(-a[idx[j]]-t*d[idx[j]]);
            if((3*k+t+9)%9==r)v=-v;
        }
        if(v<0)w[r]|=1ULL<<j;
    }
    return w;
}
static V first(const V& a){
    Word b=signs(a,V(size1));
    V v;
    for(int j=1;j<=18;j++){
        v.push_back(f(corr(b,3,j)-corr(b,6,j)));
        v.push_back(f(corr(b,4,j)-corr(b,7,j)-corr(b,4,37-j)+corr(b,7,37-j)));
    }
    v.push_back(f(total(b,3)-total(b,6)+20));
    v.push_back(f(total(b,4)-total(b,7)+total(b,2)-total(b,5)));
    return v;
}
static V second(const V& d){
    Word b=signs(V(size0+size1),d);
    V v;
    for(int j=1;j<=18;j++){
        int k=10*j%37;
        int l=corr(b,4,j)-corr(b,7,j),r=corr(b,4,k)-corr(b,7,k);
        v.push_back(f(r-l-corr(b,1,j)-corr(b,4,j)-corr(b,7,j)));
    }
    v.push_back(f(total(b,4)-total(b,7)-total(b,2)+total(b,5)));
    v.push_back(d.back());
    return v;
}
static V polar(const V& a,const V& d){
    Word b=signs(a,d);
    V v;
    for(int i=1;i<=18;i++)v.push_back(f(corr(b,1,i)-corr(b,1,37-i)));
    v.push_back(f(total(b,4)+total(b,7)-total(b,2)-total(b,5)));
    return v;
}
struct Space {
    Mat eq;V piv,free;
    Space(int n,V (*eval)(const V&)){
       auto v=eval(V(n));
       int m=v.size();
       for(int x:v)eq.push_back({f(-x)});
       for(int i=0;i<n;i++){
           V u(n);u[i]=1;
           auto w=eval(u);
           for(int j=0;j<m;j++)eq[j].push_back(f(w[j]-v[j]));
       }
       for(int i=1;i<=n;i++){
           int j=piv.size(),k=j;
           while(k<m&&!eq[k][i])k++;
           if(k==m){free.push_back(i-1);continue;}
           piv.push_back(i-1);
           swap(eq[k],eq[j]);
           if(eq[j][i]==2)for(int& x:eq[j])x=f(-x);
           for(int k=0;k<m;k++)if(k!=j&&eq[k][i]){
               int b=eq[k][i];
               for(int l=0;l<=n;l++)eq[k][l]=f(eq[k][l]-b*eq[j][l]);
           }
       }
       for(int j=piv.size();j<m;j++)require(!eq[j][0]);
       eq.resize(piv.size());
    }
    V point(int n,int i)const{
        V v(n);
        if(i>=0&&i<n)v[i]=1;
        for(unsigned j=0;j<eq.size()&&piv[j]<n;j++)
            v[piv[j]]=i<0?eq[j][0]:f(-eq[j][i+1]);
        return v;
    }
};
// Each trit uses consecutive bits (zero, 01 or 10).
static constexpr U low=0x5555555555555555ULL;
static U neg(U x){return ((x&low)<<1)|((x>>1)&low);}
static U plus0(U a,U b){
    U m=a|b;
    return ((a^b)&~neg(m))|neg(a&b);
}
static U times(U a,int b){return b==0?0:b==2?neg(a):a;}
static int digit(U a,int i){return (a>>(2*i))&3;}
static U at(int i,int v){return U(v)<<(2*i);}
static int rank0,nvar,split,freea;
static Mat acols,dcols;
static U targets,cols[37],powers[20];
static U raw,normalized,consistent,solutions,survive,exact;
static U rankhits[24];
struct Equation {
    U row[19]{};
    U a1=0,a2=0;
    void add(const Equation& e,int k=1){
        for(int i=0;i<19;i++)row[i]=plus0(row[i],times(e.row[i],k));
        a1=plus0(a1,times(e.a1,k));a2=plus0(a2,times(e.a2,k));
    }
};
static vector<Equation> components;
static vector<Equation> chunk[8],extra;
struct Coord {U a=0,b=0;};
static vector<Coord> point[5];
static Coord start;
static Coord encode(const V& u){
    Coord s;
    for(int j=0;j<size1;j++){
       if(j<21)s.a|=at(j,u[j]);else s.b|=at(j-21,u[j]);
    }
    return s;
}
static void setup(){
    Space A(size0+size1,first),D(size1,second);
    rank0=0;
    V freeplus;
    for(int v:A.free)if(v<size1)freeplus.push_back(v);
    for(unsigned j=0;j<A.eq.size();j++){
        if(A.piv[j]<size1)continue;
        targets|=at(rank0,A.eq[j][0]);
        for(int i=0;i<size0;i++)cols[i]|=at(rank0,A.eq[j][1+size1+i]);
        ++rank0;
    }
    require(rank0<=14);
    // Restore the dependent part even for individual basis coordinates
    // outside the projected subspace. Only the joined columns are valid.
    for(int i=-1;i<size0;i++){
        V a=A.point(size1,i==-1?-1:i+size1);
        a.resize(size1+size0);
        if(i>=0)a[size1+i]=1;
        acols.push_back(a);
    }
    for(int k:freeplus){auto a=A.point(size1,k);a.resize(size0+size1);acols.push_back(a);}
    freea=int(freeplus.size());
    dcols.push_back(D.point(size1,-1));
    for(int i:D.free)dcols.push_back(D.point(size1,i));
    nvar=D.free.size();
    require(nvar<=20);
    start=encode(dcols.front());
    for(auto& u:acols){
        Equation w;
        Coord a=encode(u);
        w.a1=a.a;w.a2=a.b;
        auto zero=polar(u,V(size1));
        for(int i=0;i<=nvar;i++){
            auto v=polar(u,dcols[i]);
            for(int j=0;j<19;j++){
                if(i)w.row[j]|=at(i-1,f(v[j]-zero[j]));
                else w.row[j]|=at(nvar,f(-v[j]))|at(nvar+1,f(v[j]+zero[j]));
            }
        }
        components.push_back(w);
    }
    for(int r=0;r<2;r++){
        int base=r?split:0,end=r?size0:split;
        for(int k=base;k<end;k+=5){
            auto& list=chunk[4*r+(k-base)/5];
            int count=int(powers[min(5,end-k)]);
            list.resize(count);
            for(int i=1;i<count;i++){
                for(int l=k,v=i;v;l++,v/=3)list[i].add(components[1+l],v%3);
            }
        }
    }
    for(int k=0;k<int(powers[freea]);k++){
        Equation v=components[0];
        for(int i=1+size0,s=k;s;s/=3,i++)v.add(components[i],s%3);
        extra.push_back(v);
    }
    for(int k=0;k<nvar;k+=5){
        auto& v=point[k/5];
        int n=int(powers[min(5,nvar-k)]);
        v.resize(n);
        for(int i=1;i<n;i++){
            for(int j=k,t=i;t;t/=3,j++){
                Coord a=encode(dcols[1+j]);
                v[i].a=plus0(v[i].a,times(a.a,t%3));
                v[i].b=plus0(v[i].b,times(a.b,t%3));
            }
        }
    }
}

static Coord pos,minus0;
static int mass;
static bool sums(Coord u){
    for(int k=0;k<2;k++){
        U x=u.a>>k,y=u.b>>k;
        if(pop(x&pos.a)+pop(y&pos.b)-pop(x&minus0.a)-pop(y&minus0.b)!=mass)return false;
    }
    return true;
}
static V decode0(int l,int r){
    V v;
    int u=l;
    for(int i=0;i<size0;i++){
       if(i==split)u=r;
       v.push_back(u%3);u/=3;
    }
    return v;
}
static void try_word(const Equation& w,U z,int g,int l,int r){
    ++solutions;
    Coord d=g==1?start:Coord{neg(start.a),neg(start.b)};
    for(int i=0;i<nvar;i+=5){
        int k=0;
        for(int j=min(nvar,i+5)-1;j>=i;j--)k=k*3+digit(z,j);
        auto u=point[i/5][k];
        d.a=plus0(d.a,u.a);d.b=plus0(d.b,u.b);
    }
    if(!sums({plus0(w.a1,d.a),plus0(w.a2,d.b)})||
       !sums({plus0(w.a1,neg(d.a)),plus0(w.a2,neg(d.b))}))return;
    ++survive;
    V a,v;
    for(int j=0;j<size1;j++){
        a.push_back(j<21?digit(w.a1,j):digit(w.a2,j-21));
        v.push_back(j<21?digit(d.a,j):digit(d.b,j-21));
    }
    V b=decode0(l,r);a.insert(a.end(),b.begin(),b.end());
    Word h=signs(a,v);
    for(int i=0;i<9;i++)require(total(h,i)==(i%3?1:i==0?-11:i==3?-7:13));
    // Check autocorrelation directly in the CRT coordinates.
    for(int k=0;k<9;k++)for(int j=0;j<37;j++)
        if(corr(h,k,j)!=corr(h,k*(1+3*g)%9,j*10%37)||
           corr(h,k,j)!=corr(h,k,(37-j)%37))return;
    ++exact;
    cout<<"survivor ";
    for(int i=0;i<333;i++)cout<<(h[i%9]&(1ULL<<(i%37))?'-':'+');cout<<endl;
}
static void solve(const Equation& a,int l,int r){
    U piv[20]{},coefficient=at(nvar,1)-1,fail=0;
    int rank=0;
    for(U v:a.row){
        while(v&coefficient){
            int i=__builtin_ctzll(v)/2;
            if(!piv[i]){
                piv[i]=times(v,digit(v,i));++rank;
                break;
            }
            v=plus0(v,times(piv[i],3-digit(v,i)));
        }
        if(!(v&coefficient))fail|=v;
    }
    ++rankhits[rank];
    if((fail&at(nvar,3))&&(fail&at(nvar+1,3)))return;
    for(int g=1;g<=2;g++){
       if(fail&at(nvar+g-1,3))continue;
       ++consistent;
       for(int k=0;k<int(powers[nvar-rank]);k++){
           int b=k;U x=0;
           for(int j=nvar-1;j>=0;j--){
              int t=0;
              if(!piv[j]){t=b%3;b/=3;}
              else{
                  int w=digit(piv[j],nvar+g-1);
                  t=f(w-pop(x&piv[j])+pop(neg(x)&piv[j]));
              }
              x|=at(j,t);
           }
           try_word(a,x,g,l,r);
       }
    }
}
static vector<array<int,3>> orbits;
static void join(int left,int right){
    ++raw;
    // Select the largest cyclic ordering of the first nonconstant
    // orbit, testing only the same initial orbit subset as graph6.
    for(auto& v:orbits){
        int t[3];
        for(int j=0;j<3;j++){
            int i=v[j];t[j]=(i<split?left/powers[i]:right/powers[i-split])%3;
        }
        if(t[0]==t[1]&&t[0]==t[2])continue;
        if(t[0]<t[1]||t[0]<=t[2])return;
        break;
    }
    ++normalized;
    Equation z;
    for(int k=0;k<2;k++){
        int count=k?size0-split:split;
        for(int i=0,x=k?right:left;i<count;i+=5,x/=243)
            z.add(chunk[4*k+i/5][x%243]);
    }
    for(auto& h:extra){
        Equation v=z;v.add(h);
        solve(v,left,right);
    }
}
struct Rec {U key;int code,next;};
static vector<Rec> list0;
static vector<int> head;
static int need0[3];
static int min0[2][38],max0[2][38];
static void half(int j,int side,int code,U v,int a,int b,int c){
    int low=min0[side][j],high=max0[side][j];
    for(int x:{need0[0]-a,need0[1]-b,need0[2]-c})if(x<low||x>high)return;
    if(j==(side?size0:split)){
        if(side){a=need0[0]-a;b=need0[1]-b;v=plus0(targets,neg(v));}
        require(abs(a)<=split&&abs(b)<=split);
        U key=(v<<12)|(U(a+20)<<6)|U(b+20);
        U slot=((key*0x517cc1b727220a95ULL)>>32)&(head.size()-1);
        if(side){
           for(int i=head[slot];i!=-1;i=list0[i].next)
               if(list0[i].key==key)join(list0[i].code,code);
        }else{
           int k=list0.size();
           list0.push_back({key,code,head[slot]});
           head[slot]=k;
        }
        return;
    }
    int x=p[zsite[j]],u=int(powers[j-(side?split:0)]);
    half(j+1,side,code,v,a+x,b,c);
    half(j+1,side,code+u,plus0(v,cols[j]),a,b+x,c);
    half(j+1,side,code+2*u,plus0(v,neg(cols[j])),a,b,c+x);
}
int main(int argc,char** argv){
    require(argc==2);
    int k=atoi(argv[1]);
    string u,s;
    for(int j=0;j<=k;j++)require(bool(cin>>u>>s)&&s.size()==39);
    int lg[37]={};lg[0]=12;
    for(int i=0,t=1;i<36;i++,t=t*2%37)lg[t]=i%12;
    int base=0;
    V vp,vn;
    for(int j=0;j<37;j++){
        int i=3*lg[j];
        p[j]=2*int(s[i]-'0')-3;q[j]=2*int(s[i+1]-'0')-3;
        require(s[i+1]==s[i+2]);
        base+=abs(p[j])==3?p[j]/3:p[j];
        if(abs(p[j])==1){idy[j]=zsite.size();zsite.push_back(j);}
        if(abs(q[j])==1){
            idx[j]=site.size();site.push_back(j);
            vp.push_back(q[j]==1);vn.push_back(q[j]==-1);mass+=q[j];
        }
    }
    require(mass%3==0);mass/=3;
    size0=zsite.size();size1=site.size();
    split=size0/2;
    require(size0<=28&&size1<=37);
    pos=encode(vp);minus0=encode(vn);
    require(pop(pos.a|minus0.a)+pop(pos.b|minus0.b)==size1);
    for(int i=0;i<12&&int(orbits.size())<split/3;i++){
        int j=(1<<i)%37;
        if(abs(p[j])==1)orbits.push_back({idy[j],idy[10*j%37],idy[26*j%37]});
    }
    need0[0]=(base+11)/2;need0[1]=(base+7)/2;need0[2]=(base-13)/2;
    powers[0]=1;for(int i=1;i<=19;++i)powers[i]=3*powers[i-1];
    setup();
    cout<<"size "<<size0<<" "<<size1<<" "<<rank0<<" "<<freea<<" "<<nvar<<endl;
    for(int side:{0,1}){
        for(int j=0;j<=size0;j++)for(int a=0;a<size0;a++){
            if(a<j&&(!side||a>=split))continue;
            int x=p[zsite[a]];
            if(x>0)max0[side][j]+=x;else min0[side][j]+=x;
        }
    }
    U cap=1;while(cap<powers[split])cap*=2;
    head.assign(cap,-1);list0.reserve(powers[split]);
    for(int side:{0,1})half(side?split:0,side,0,0,0,0,0);
    cout<<"result "<<list0.size()<<" "<<raw<<" "<<normalized<<" "<<consistent<<" "<<solutions<<" "<<survive<<" "<<exact<<endl;
    cout<<"ranks";for(int i=0;i<=nvar;i++)cout<<" "<<rankhits[i];cout<<endl;
}
