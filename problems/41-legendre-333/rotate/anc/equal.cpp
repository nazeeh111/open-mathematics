#include "affine.hpp"
struct Choice{R v;Z k;};
struct Run{
    Base b;
    vector<Choice> a[6];
    vector<int> edge[6];
    void add(int t,R v,int h){
       if(h<6){
          for(int i=0;i<(b.ix[t][h]==27?1:3);++i){v[h]=i;add(t,v,h+1);}
          return;
       }
       Z z{};
       for(int u=0;u<6;++u)for(int j=0;j<37;++j){
          int x=at[j],y=at[(j+(1<<u))%37];
          int i=x<6?v[x]:0,k=y<6?v[y]:0;
          int l=t/3*3+(t+2)%3,r=t/3*3+(t+1)%3;
          z[u]+=b.w[t][y]*b.w[l][x]*k-b.w[t][x]*b.w[r][y]*i;
          z[u+6]+=b.w[t][x]*b.w[t][y]*(k-i)*(k-i);
       }
       for(int& x:z)x=m(x);
       a[t].push_back({v,z});
    }
    void prepare(){
       for(int t=0;t<6;++t)add(t,{},0);
       for(int t=0;t<6;++t){
          int h=t/3*3+(t+1)%3;
          for(const auto& c:a[t])for(const auto& q:a[h]){
             int g=0;
             for(int f=0;f<6;++f){
                int v=0;
                for(int j=0;j<37;++j){
                   int x=at[j],y=at[(j+(1<<f))%37];
                   int s=(y<6?q.v[y]:0)-(x<6?c.v[x]:0);
                   v+=b.w[t][x]*b.w[h][y]*s*s;
                }
                g|=m(v)<<(4*f);
             }
             edge[t].push_back(g);
          }
       }
    }
    int next(int t)const{return t/3*3+(t+1)%3;}
    struct Box{int i,j,k,u,link;};
    vector<Box> list;
    vector<int> header;
    U matches=0,accepted=0,raw=0;
    int key(Z x,Z y,Z z,int s){
       int k=0;
       for(int i=0;i<12;++i)k=3*k+m(s*(x[i]+y[i]+z[i]));
       return k;
    }
    R perm{};
    void meet(int side){
       int x=perm[3*side],y=perm[3*side+1],z=perm[3*side+2];
       for(int i=0;i<int(a[x].size());++i)for(int j=0;j<int(a[y].size());++j)
       for(int k=0;k<int(a[z].size());++k){
           int q=key(a[x][i].k,a[y][j].k,a[z][k].k,side?-1:1);
           if(!side){
              list.push_back({i,j,k,0,header[q]});header[q]=int(list.size())-1;continue;
           }
           ++raw;
           for(int n=header[q];n>=0;n=list[n].link){
              ++matches;
              auto& p=list[n];R s{};
              s[perm[0]]=p.i;s[perm[1]]=p.j;s[perm[2]]=p.k;s[x]=i;s[y]=j;s[z]=k;
              int u=0;
              for(int t=0;t<6;++t){
                 int h=next(t);u+=edge[t][s[t]*a[h].size()+s[h]];
              }
              bool ok=true;
              for(int v=u;v;v>>=4)if((v&15)%3){ok=false;break;}
              if(!ok)continue;
              ++accepted;
              U code=0;
              for(int t=0;t<6;++t)for(int r=0;r<6;++r)
                 if(b.ix[t][r]<27)code=3*code+a[t][s[t]].v[r];
              cout<<code<<"\n";
           }
       }
    }
    void solve(){
        prepare();
        U limit=UINT64_MAX;
        for(int i=0;i<64;++i)if(__builtin_popcount(i)==3){
           U x=1,y=1;
           for(int j=0;j<6;++j)((i>>j)&1?x:y)*=a[j].size();
           if(x<=y&&y<limit){
              limit=y;int r=0,t=3;
              for(int j=5;j>=0;--j)perm[(i>>j)&1?r++:t++]=j;
           }
        }
        header.assign(531441,-1);list.reserve(1594323);
        meet(0);meet(1);
        cout<<"done "<<b.k<<' '<<list.size()<<' '<<raw<<' '<<matches<<' '<<accepted<<endl;
        assert(list.size()*raw==7625597484987ULL);
    }
};
int main(int argc,char**argv){
   assert(argc==2);init();int k=atoi(argv[1]);
   if(k<0){
      Short p;p.make();int n=0;
      for(auto v:p.pairs){
         cout<<v.f;bool even=true;
         for(int t=0;t<6;++t)for(int i=0;i<3;++i){
            int val=(t<3?v.x:v.y)[(t%3)+3*i];
            if((val-center(t,i,v.f))%4)even=false;
         }
         for(auto a:{v.x,v.y})for(int x:a)cout<<' '<<x;
         cout<<"\n";n+=even;
      }
      cout<<"patterns "<<p.pairs.size()<<' '<<n<<endl;
      assert(n==20);return 0;
   }
   for(int i=0;i<9;++i){
      Run r{};r.b.read(i);if(i==k)r.solve();
   }
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
