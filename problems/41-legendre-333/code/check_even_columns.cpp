// Check the three low-energy targets by simultaneous squaring over F_3.
// The two bit planes represent coefficients +1 and -1 in the 37-group ring.
// No quotient by decimations. Orbit weights are counted on individual pairs.
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <algorithm>
using namespace std;
using U=uint64_t;
static constexpr U all=(U(1)<<37)-1;
struct Vec{U a=0,b=0;};
static Vec opp(Vec v){return {v.b,v.a};}
static Vec plus3(Vec v,Vec w){
    U a=v.a^w.a,b=v.b^w.b;
    return {(a&~b)|(v.b&w.b),(b&~a)|(v.a&w.a)};
}
static U rot(U x,int k){return ((x<<k)&all)|(x>>(37-k));}
static Vec rot(Vec w,int k){return {rot(w.a,k),rot(w.b,k)};}
static Vec mon(int j,int v){
    U b=U(1)<<j;
    int t=(v%3+3)%3;return {t==1?b:0,t==2?b:0};
}
static void test(bool b){if(!b)exit(2);}
static int w[3][4]={{43,0,0,0},{67,12,-3,-6},{28,6,3,-3}};
static int sums[3][3]={{-5,-3,9},{-13,5,9},{-13,7,7}};
static U pass,total;
static Vec chi,target;
static int n,ct,id;
static int row[3][37],paf[37];
static U lists,good,solve;
static int read(Vec v,int i){return int(v.a>>i&1)-int(v.b>>i&1);}
static void restore(int j,Vec v,Vec z){
    if(j==19){
        ++lists;
        for(int r=0;r<3;r++){
            int s=0;for(int w:row[r])s+=w;
            if(s!=sums[id][r])return;
        }
        ++good;
        for(int d=0;d<=18;d++){
            int c=0;
            for(auto& r:row)for(int i=0;i<37;i++)c+=r[i]*r[(i+d)%37];
            if(3*c!=paf[d])return;
        }
        ++solve;
        return;
    }
    int e=read(chi,j);
    for(int a:{-3,-1,1,3}){
        if((a-e-read(z,j))%3)continue;
        for(int b:{-3,-1,1,3}){
            int c=3*e-a-b;
            if(abs(c)>3||(b-c-read(v,j))%3)continue;
            row[0][j]=row[0][37-j]=a;
            row[1][j]=row[1][37-j]=b;
            row[2][j]=row[2][37-j]=c;
            restore(j+1,v,z);
        }
    }
}
static void check(Vec q,Vec r){
    ++total;
    // If m=delta and z=A0-m, 2z=C_A(1)+q*q modulo three.
    // C_A(1)=(C_x-4T)/3. Thus A0-chi=m-chi-C_A(1)-q*q.
    Vec a=plus3(target,opp(r));
    if(int(a.a&1)-int(a.b&1)!=ct)return;
    U h=all&~(q.a|q.b|U(1));
    if(((a.a&chi.a)|(a.b&chi.b))&h)return;
    if(__builtin_popcountll((a.a|a.b)&h)!=2*n)return;
    ++pass;
    restore(1,q,a);
}
static void add_term(int j,int t,Vec q,Vec square){
    if(t<0||t>j)return;
    if(!j){check(q,square);return;}
    add_term(j-1,t,q,square);
    if(!t)return;
    // Introducing ±(X^j+X^(-j)) adds a constant quadratic
    // term and one of the two signed double products.
    Vec x{(U(1)<<j)|(U(1)<<(37-j)),0};
    Vec v=plus3(rot(q,j),rot(q,37-j));
    Vec z=plus3(square,{(U(1)<<(2*j))|(U(1)<<(37-2*j)),1});
    add_term(j-1,t-1,plus3(q,x),plus3(z,opp(v)));
    add_term(j-1,t-1,plus3(q,opp(x)),plus3(z,v));
}
int main(int argc,char**argv){
  test(argc==2);
  id=atoi(argv[1]);test(0<=id&&id<3);
  int* p=w[id];
  int x[37]={1},pos[37]{};
  for(int i=1;i<37;i++)x[i]=-3;
  for(int i=1;i<37;i++)x[i*i%37]=3;
  for(int j=0,t=1;j<36;j++,t=2*t%37)pos[t]=1+j%3;
  for(int d=0;d<37;d++){
     int u=0;
     for(int j=0;j<37;j++)u+=x[j]*x[(j+d)%37];
     paf[d]=u+8*p[pos[d]];
     u-=4*p[pos[d]];test(u%3==0);u/=3;
     int b=d?x[d]/3:0;
     chi=plus3(chi,mon(d,b));
     target=plus3(target,mon(d,(d==0)-b-u));
  }
  for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2){
     int c=1-a-b;
     if(abs(c)>3)continue;
     if((sums[id][0]-a)%4||(sums[id][1]-b)%4||(sums[id][2]-c)%4)continue;
     int rem=p[0]-(3*(a*a+b*b+c*c)-1)/8;
     if(rem<0||rem%6)continue;
     Vec q=mon(0,b-c);
     ct=(a+4)%3-1; // centered residue of a
     row[0][0]=a;row[1][0]=b;row[2][0]=c;
     pass=total=lists=good=solve=0;
     for(n=0;18*n<=rem;n++)add_term(18,rem/6-3*n,q,mon(0,(b-c)*(b-c)));
     cout<<id<<" "<<a<<" "<<b<<" "<<c<<" "<<total<<" "<<pass<<" "<<lists<<" "<<good<<" "<<solve<<endl;
  }
}
