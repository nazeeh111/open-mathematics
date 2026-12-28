// Independently lift by choosing minority depths. Fix two in the
// center and one in the moving coset, then test the row energy first.
#include <array>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <vector>
#include <string>
using namespace std;
using T=array<int,3>;
using L=array<int,9>;
struct Part{L x{};int v[108][3]{};};
int co[333];
int place(int r,int j){return (37*r+297*j)%333;}
int main(){
 int cut;cin>>cut;assert(cut==25846028);
 for(int& x:co)cin>>x;
 string label;int index=0;
 while(cin>>label){
    assert(label.size()==111);
    auto value=[&](int r,int j){return 2*(label[place(r,j)%111]-'0')-3;};
    vector<Part> list[5];
    for(int k=0;k<=4;++k){
       int col=k?1<<(k-1):0;
       T q={value(0,col),value(1,col),value(2,col)};
       for(int u=0;u<9;++u){
          if(!k&&u)continue;
          bool valid=true;
          for(int h=0,j=col;h<(k?9:1);++h,j=j*16%37)
             for(int t=0;t<3;++t)if(q[t]!=value((t+h*u)%3,j))valid=false;
          if(!valid)continue;
          for(int mask=0;mask<27;++mask){
             T p={mask%3,mask/3%3,mask/9};
             for(int t=0;t<3;++t)if(abs(q[t])==3&&p[t])goto skip;
             if((k==0&&(p[0]||p[1]))||(k==3&&p[0]))continue;
             {
               Part a{};
               for(int h=0,j=col;h<(k?9:1);++h,j=j*16%37)
                 for(int l=0;l<9;l++){
                   int t=l%3,r=(l+u*h)%9;
                   int s=abs(q[t])==3?q[t]/3:l/3==p[t]?-q[t]:q[t];
                   a.x[r]+=s;
                   if(s<0)continue;
                   int y=place(r,j);
                   for(int d=332,f=0;d>=167;--d)if(d%3&&d%37){
                      for(int i=0;i<3;i++)a.v[f][i]+=2*co[(y*d+i*111)%333];
                      ++f;
                   }
                 }
               list[k].push_back(a);
             }
             skip:;
          }
       }
    }
    int64_t sum=0,energy=0,hits=0;
    for(auto& a:list[0])for(auto& b:list[4])for(auto& c:list[3])for(auto& d:list[2])for(auto& e:list[1]){
       ++sum;int y=0;
       for(int j=0;j<9;j++){
          int x=a.x[j]+b.x[j]+c.x[j]+d.x[j]+e.x[j];
          y+=x*x;
       }
       if(y>585)continue;
       ++energy;int f=0;
       for(;f<108;++f){
           int64_t w=0;
           for(int l=0;l<3;++l){
              int64_t u=a.v[f][l]+b.v[f][l]+c.v[f][l]+d.v[f][l]+e.v[f][l];
              w+=u*u;
           }
           if(2*w>3LL*25846500*25846500)break;
       }
       if(f==108)++hits;
    }
    cout<<"second "<<index++<<' '<<sum<<' '<<energy<<' '<<hits<<endl;
    assert(sum*27==387420489&&hits==0);
 }
 assert(index==2);
}
