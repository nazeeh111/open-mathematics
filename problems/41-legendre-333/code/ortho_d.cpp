#include "ortho.hpp"
#include <unordered_set>
// Read cosine table and all surviving V signatures of the requested type.
// Print every D with a matching signature, retaining all collisions.
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 need(argc==2||argc==3);prepare();int h=atoi(argv[1]);
 int c0[]={2,2,-1},s0[]={2,-4,-4};
 int c1[]={-1,2,-1,2,-1},s1[]={2,8,8,-10,-10};
 bool extra=argc==3;
 need(!extra||string(argv[2])=="extra");
 need(h>=0&&h<(extra?5:3));
 int *cc=extra?c1:c0,*ss=extra?s1:s0;
 unordered_set<U> keys;
 U s;
 while(cin>>s)keys.insert(s);
 need(!keys.empty());
 Source src;
 U count=0;
 auto take=[&](const Vec& a){
     Six f;
     for(int j=0;j<6;j++)f[j]=dot(a,a,gen[j]);
     U k=key(f);
     if(keys.count(k)){
        need(mass(a)==ss[h]&&norm2(a)<=167&&unpack(pack(a))==a);
        cout<<"d "<<h<<" "<<pack(a)<<" "<<k<<"\n";++count;
     }
 };
 src.run(cc[h],ss[h],167,12925000,take);
 cout<<"done "<<h<<" "<<src.tried<<" "<<src.accepted<<" "<<keys.size()<<" "<<count<<endl;
}
