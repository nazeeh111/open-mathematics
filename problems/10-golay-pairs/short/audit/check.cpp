// Independent enumeration for the count review. Indices increase from left to right.
// No project imports. Compile as C++17 with assertions on.
#ifdef NDEBUG
#error "Assertions are part of this test"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Row=vector<int>;
using Pair=pair<Row,Row>;
using Sig=array<int8_t,19>;
using Entry=pair<Sig,unsigned>;
using Key=pair<int,int>;

Row row(unsigned mask, int n, int sign=1) {
  Row x(n);
  for (int i=0;i<n;++i) x[i]=(mask>>i & 1) ? -sign : sign;
  return x;
}
int corr(const Row& x, int j) {
  int s=0;
  for(int i=0;i+j<(int)x.size();++i) s+=x[i]*x[i+j];
  return s;
}
bool golay(const Pair& F) {
  assert(F.first.size()==F.second.size());
  for (int i=0;i<(int)F.first.size();++i)
    if (abs(F.first[i])!=1 || abs(F.second[i])!=1) return false;
  for(int j=1;j<(int)F.first.size();++j)
    if(corr(F.first,j)+corr(F.second,j)) return false;
  return true;
}
// All ordered binary pairs. Compute every original positive, nonwrapping
// lag on each row independently, pair opposite vectors, restore both signs.
vector<Pair> enumerate(int n) {
  vector<Entry> tab;
  for(unsigned m=0;m<(1u<<n);m+=2) {
    Row x=row(m,n);
    Sig c{};
    for (int j=1;j<n;++j) c[j-1]=corr(x,j);
    tab.push_back({c,m});
  }
  sort(tab.begin(),tab.end());
  vector<Pair> out;
  for(const auto& [c,m] : tab) {
    Sig opposite{};
    for (int j=1;j<n;++j) opposite[j-1]=-c[j-1];
    auto i=lower_bound(tab.begin(),tab.end(),Entry{opposite,0u});
    while (i!=tab.end() && i->first==opposite) {
      for (int a:{-1,1}) for (int b:{-1,1}) {
        out.push_back({row(m,n,a),row(i->second,n,b)});
        assert(golay(out.back()));
      }
      ++i;
    }
  }
  assert(set<Pair>(out.begin(),out.end()).size()==out.size());
  cout<<"n="<<n<<" rows with positive first sign="<<tab.size()
      <<" ordered binary Golay pairs="<<out.size()<<'\n';
  return out;
}
// Try all five-site supports with minimum zero and span < n,
// both sign assignments with A[0]=+1, and all nonzero norm lags.
// No preselection by the shape classification or start table.
vector<Pair> candidates(int n) {
  vector<Pair> out;
  long long raw=0;
  for(int i=1;i<n;++i) for(int j=i+1;j<n;++j)
  for(int k=j+1;k<n;++k) for(int l=k+1;l<n;++l) {
    int p[]={0,i,j,k,l};
    for(unsigned signs=0;signs<512;++signs) {
      ++raw;
      int a[5],b[5],c[20]={};
      for(int u=0;u<5;++u) {
        a[u]=((signs<<1)>>u & 1) ? -1 : 1;
        b[u]=(signs>>(4+u) & 1) ? -1 : 1;
        for(int v=0;v<u;++v) c[p[u]-p[v]]+=a[u]*a[v]+b[u]*b[v];
      }
      if(any_of(c+1,c+n,[](int z){return z!=0;})) continue;
      Row A(l+1), B(l+1);
      for (int u=0;u<5;++u) {A[p[u]]=a[u]; B[p[u]]=b[u];}
      out.push_back({A,B});
    }
  }
  cout<<"n="<<n<<" supports and signs tried="<<raw
      <<" complementary normalized candidates before determinant="<<out.size()<<'\n';
  return out;
}
bool congruent(const Pair& F,const Pair& H,int h=1) {
  int c[64]={};
  int m=H.first.size(),n=F.first.size();
  assert(n+(m-1)*h<=64);
  if((F.first[0]*H.second[0]-F.second[0]*H.first[0])%5) return false;
  for(int j=0;j<m;++j) if (H.first[j] || H.second[j])
    for (int i=0;i<n;++i)
      c[i+h*j]+=F.first[i]*H.second[j]-F.second[i]*H.first[j];
  for(int v:c) if(v%5) return false;
  return true;
}
Pair perpendicular(const Pair& H) {
  Pair R={Row(H.second.rbegin(),H.second.rend()),Row(H.first.rbegin(),H.first.rend())};
  int t=R.first[0];
  for(int& v:R.first) v*=t;
  for(int& v:R.second) v*=-t;
  return R;
}
bool earlierTriple(const Pair& H) {
  int count=0;
  for(int i=0;i<(int)H.first.size();++i)
    count+=(H.first[i]*H.second[i]==H.second[0]);
  assert(count==2 || count==3);
  return count==3;
}
Pair direct(const Pair& F,const vector<Pair>& possible) {
  vector<Pair> hits;
  for(const Pair& H:possible) if(congruent(F,H)) hits.push_back(H);
  if(hits.empty()) return {};
  assert(hits.size()==2 && hits[0]==perpendicular(hits[1]));
  assert(earlierTriple(hits[0])!=earlierTriple(hits[1]));
  return earlierTriple(hits[0]) ? hits[0] : hits[1];
}
Pair dilate(const Pair& H,int h) {
  Row a((H.first.size()-1)*h+1), b(a.size());
  for (int i=0;i<(int)H.first.size();++i) {a[h*i]=H.first[i]; b[h*i]=H.second[i];}
  return {a,b};
}
// Read the shift locations from division alone, then compare with the
// predicted unreflected and reflected tile starts.
pair<int,Key> checkQuotient(const Pair& F,const Pair& H) {
  int n=F.first.size(),w=H.first.size()-1;
  Row triple,dbl;
  int h=0;
  for(int j=0;j<=w;++j) if(H.first[j]) {
    h=gcd(h,j);
    (H.first[j]*H.second[j]==H.second[0] ? triple : dbl).push_back(j);
  }
  assert(triple.size()==3 && dbl.size()==2);
  int s=triple[1],r=dbl[0];
  assert(triple[0]==0 && triple[2]==2*s && dbl[1]==r+2*s && w==r+2*s);
  assert(H.first[2*s]==-1 && H.first[r]==H.first[w]);
  assert(h==gcd(r,s) && n%(10*h)==0);
  Row c(2*n),d(2*n);
  for(int i=0;i<n;++i) for(int j=0;j<=w;++j) {
    c[n+i-j]+=H.first[j]*F.first[i]+H.second[j]*F.second[i];
    assert(i+j<2*n);
    d[i+j]+=H.first[j]*F.second[i]-H.second[j]*F.first[i];
  }
  Key shape{r/h,s/h};
  map<Key,Key> starts{{{1,3},{2,0}},{{2,3},{1,0}},{{3,1},{0,4}},{{4,1},{0,3}}};
  auto [u,v]=starts.at(shape);
  set<int> C,D,expectedC,expectedD;
  for(int i=0;i<2*n;++i) {
    if(c[i]) {assert(abs(c[i])==10); C.insert(i-n);}
    if(d[i]) {assert(abs(d[i])==10); D.insert(i);}
  }
  for(int i=0;i<h;++i) for(int j=0;j<n/(10*h);++j) {
    expectedC.insert(u*h+i+10*h*j);
    expectedD.insert(v*h+w+i+10*h*j);
  }
  assert(C==expectedC && D==expectedD);
  return {h,shape};
}
long arrays(int h,int l) {
  int m=h*l;
  long count=0;
  for (unsigned i=0;i<(1u<<m);++i) for (unsigned j=0;j<(1u<<m);++j) {
    Row A=row(i,m),B=row(j,m);
    bool ok=true;
    for(int dx=1-h;dx<h;++dx) for(int dy=1-l;dy<l;++dy) if(dx || dy) {
      int c=0;
      for(int x=0;x<h;++x) for(int y=0;y<l;++y)
        if(x+dx>=0 && x+dx<h && y+dy>=0 && y+dy<l) {
          int p=x+h*y,q=x+dx+h*(y+dy);
          c+=A[p]*A[q]+B[p]*B[q];
        }
      if(c) ok=false;
    }
    count+=ok;
  }
  return count;
}
Pair concat(const Pair& seed) {
  Pair F{seed.first,seed.first};
  for(int b:seed.second) {F.first.push_back(b); F.second.push_back(-b);}
  return F;
}
Pair revY(Pair F) {reverse(F.second.begin(),F.second.end()); return F;}
Row parse(string signs) {
  Row x;
  for(char ch:signs) {assert(ch=='+' || ch=='-'); x.push_back(ch=='+'?1:-1);}
  return x;
}
int main() {
  auto seeds=enumerate(10),longer=enumerate(20);
  auto p10=candidates(10),p20=candidates(20);
  map<Pair,Pair> seedColumn;
  for(const Pair& S:seeds) {
    Pair H=direct(S,p10);
    assert(!H.first.empty());
    seedColumn[S]=H;
  }
  set<Pair> good20;
  for (int n:{10,20}) {
    const auto& all=n==10 ? seeds : longer;
    const auto& possible=n==10 ? p10 : p20;
    map<int,long> counts;
    map<int,set<Pair>> forms;
    map<int,map<Key,long>> shapes;
    long bad=0,good=0;
    for(const Pair& F:all) {
      Pair H=direct(F,possible);
      int matches=0,spacing=0;
      if(!H.first.empty()) {
        auto [h,shape]=checkQuotient(F,H);
        ++counts[h]; ++shapes[h][shape]; forms[h].insert(H);
        spacing=h; ++good;
        if(n==20) good20.insert(F);
      } else ++bad;
      for(int h=1;h<=n/10;++h) if((n/10)%h==0)
        for(const auto& [S,Q]:seedColumn) if(congruent(F,S,h)) {
          assert(h==spacing && H==dilate(Q,h));
          ++matches;
        }
      assert(matches==(spacing ? 4 : 0));
    }
    cout<<"n="<<n<<" short="<<good<<" absent="<<bad
        <<" mismatches of dilation or seed multiplicity=0\n";
    for(int h=1;h<=n/10;++h) if((n/10)%h==0) {
      long a=arrays(h,n/(10*h));
      cout<<"  h="<<h<<" ordered arrays="<<a<<" distinct canonical H="<<forms[h].size()
          <<" direct count="<<counts[h]<<" predicted="<<32*a<<" primitive (r,s) frequencies";
      for(auto [shape,count]:shapes[h])
        cout<<" ("<<shape.first<<','<<shape.second<<")="<<count;
      cout<<'\n';
      assert(counts[h]==32*a && forms[h].size()==32 && shapes[h].size()==4);
    }
  }
  set<Pair> all20(longer.begin(),longer.end());
  int reoriented=0,both=0;
  for (const Pair& S:seeds) {
    Pair F=concat(S);
    assert(golay(F) && all20.count(F) && !good20.count(F));
    assert(all20.count(revY(F)));
    reoriented+=good20.count(revY(F));
  }
  for (const Pair& F:good20) both+=good20.count(revY(F));
  cout<<"concatenations checked="<<seeds.size()<<" short=0 short after Y reversal="<<reoriented
      <<" both orientations short among all pairs="<<both<<'\n';
  Pair S{parse("+++++-+--+"),parse("++--+++-+-")};
  assert(golay(S) && seedColumn.count(S));
  Pair F=concat(S);
  assert(golay(F) && all20.count(F) && !good20.count(F));
  cout<<"quoted example has nine zero lags, concatenation 19 zero lags, short=0; reversed Y short="
      <<good20.count(revY(F))<<'\n';
  for(int d:{5,17,85})
    cout<<"n=170 d="<<d<<" squared="<<d*d<<" even lower bound with exclusions="
        <<(d==85 ? 2*d : 4*d)<<" det(F,U) coefficient mod d="<<170%d<<'\n';
}
