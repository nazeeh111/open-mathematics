#include "measure.hpp"
struct Plain{
   Model& m;
   vector<int> head;
   struct Link{U key,code;int next;};
   vector<Link> left;
   U count[2]{},power=1;
   vector<U> answer;
   void run(int side,int k,int hi,Vec q,U code,Vec v){
       if(k==hi){
          ++count[side];
          if(side)q=-q;
          assert(!(q.mask()&six));
          U key=(q.p>>6)|(q.n<<24);
          int h=(key*0x9e3779b97f4a7c15ULL)>>43;
          if(!side){
             left.push_back({key,code,head[h]});
             head[h]=int(left.size())-1;
          }else for(int u=head[h];u>=0;u=left[u].next){
             auto& p=left[u];
             if(key==p.key)answer.push_back(m.cut<=13?p.code*power+code:code*power+p.code);
          }
          return;
       }
       Vec delta=m.linear[k];
       for(U x=v.p;x;x&=x-1)delta=delta+m.poly[lead(x)][k];
       for(U x=v.n;x;x&=x-1)delta=delta-m.poly[lead(x)][k];
       run(side,k+1,hi,q,3*code,v);
       q=q+m.poly[k][k];
       run(side,k+1,hi,q+delta,3*code+1,{v.p|(1ULL<<k),v.n});
       run(side,k+1,hi,q-delta,3*code+2,{v.p,v.n|(1ULL<<k)});
   }
   explicit Plain(Model& x):m(x){}
   void search(){
       int low=m.cut<=13?0:m.cut,hi=low==0?m.cut:27;
       U n=1;for(int i=0;i<27;++i){
          if(i>=m.cut)power*=3;
          if(i>=low&&i<hi)n*=3;
       }
       for(int i=0;i<m.cut;++i)for(int j=m.cut;j<27;++j)assert(!m.poly[i][j].mask());
       assert(n<=1594323);head.assign(1<<21,-1);left.reserve(n);
       run(0,low,hi,{},0,{});run(1,low==0?hi:0,low==0?27:low,{},0,{});
       sort(answer.begin(),answer.end());
       assert(count[0]*count[1]==7625597484987ULL);
       for(auto z:answer)cout<<z<<'\n';
       cout<<"even "<<m.id<<' '<<count[0]<<' '<<count[1]<<' '<<answer.size()<<endl;
   }
};
int main(int argc,char**argv){
    assert(argc==2);
    for(int i=0;i<9;++i){
       Model m{};m.input(i);
       if(atoi(argv[1])!=i)continue;
       m.fit();Plain(m).search();cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
