// Exhaust every finite polynomial/shear constraint for a candidate raw Z/4 dual.
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 ifstream in(argv[1],ios::binary);int nq;in.read((char*)&nq,4);
 vector<unsigned char> coeff(512*512);in.read((char*)coeff.data(),coeff.size());
 auto b=[&](int i,int j){return int(coeff[i*512+j]);};
 vector<int> diag(512);for(int i=0;i<512;i++)diag[i]=b(i,i);
 int found=0;long long checked=0;
 for(int q=0;q<nq;q++){
  int a,h;in.read((char*)&a,4);in.read((char*)&h,4);
  bool global=h<0;int base=global?-h-1:0;
  int orb[512][4];in.read((char*)orb,sizeof orb);
  auto report=[&](const char*tag,int i,int j){cout<<tag<<' '<<a<<' '<<h<<' '<<i<<' '<<j<<'\n';return ++found>=128;};
  int onevals[512];
  for(int i=0;i<512;i++){
   int z=0;for(int t=0;t<4;t++){z+=diag[orb[i][t]];for(int u=0;u<t;u++)if(orb[i][u]!=orb[i][t])z+=b(orb[i][u],orb[i][t]);}onevals[i]=z;
  }
  for(int i=0;i<512;i++){
   int one=0,two=0;
   for(int t=0;t<4;t++){
    one+=diag[orb[i][t]];
    for(int u=0;u<t;u++)if(orb[i][u]!=orb[i][t])two+=b(orb[i][u],orb[i][t]);
   }
   if(global){
    int reference=2*(diag[0]+diag[base]+b(0,base));
    ++checked;if((onevals[i]-reference)%4 && report("goodone",i,base))return 0;
   }else{
   ++checked;if((one+two)%4 && report("one",i,i))return 0;
   ++checked;if((2*one)%4 && report("two",i,i))return 0;
   }
   for(int j=0;j<512;j++){
    int shear=0;for(int t=0;t<4;t++)if(orb[i][t]!=j)shear+=b(orb[i][t],j);
    if(!global){++checked;if((2*shear)%4 && report("shear",i,j))return 0;}
    if(j<=i)continue;
    int cross=0,comm=0;
    for(int t=0;t<4;t++){
     if(orb[i][t]!=orb[j][t])cross+=b(orb[i][t],orb[j][t]);
     comm+=orb[i][t]==orb[j][t]?0:b(orb[i][t],orb[j][t]);
     for(int u=0;u<t;u++){
      if(orb[i][u]!=orb[j][t])cross+=b(orb[i][u],orb[j][t]);
      if(orb[j][u]!=orb[i][t])cross+=b(orb[j][u],orb[i][t]);
     }
    }
    ++checked;if((cross+onevals[i]+onevals[j])%4 && report(global?"goodpair":"pair",i,j))return 0;
    if(!global){++checked;if((2*comm)%4 && report("comm",i,j))return 0;}
   }
  }
 }
 cerr<<"checked "<<checked<<" constraints; violations "<<found<<'\n';
}
