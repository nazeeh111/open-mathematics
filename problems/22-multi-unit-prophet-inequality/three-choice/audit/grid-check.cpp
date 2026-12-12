#ifdef NDEBUG
#error Enable assertions for the cross-check
#endif
#define main original_grid_main
#include "../upper.cpp"
#undef main
#include <limits>
#include <cassert>
#include <map>
#include <array>
// Independently certify the maximum over the raw actions by pairwise
// inequalities. For an action to dominate, all smaller indices give an
// upper bound on its price and all larger indices give a lower bound.
constexpr I scale0=1000000000,K0=9000,M0=50,T=401,R0=200;
struct interval{I from,through,idx;};
int main(){
  std::ifstream in("../h.txt");
  std::vector<I> h(1681);
  for (I &x:h) {assert(bool(in>>x));assert(x>=320000000 && x<=1772000000);}
  assert(std::is_sorted(h.begin(),h.end()));
  std::vector<interval> intervals;
  for(I l=1680;l>=0;--l){
    I lo=INT64_MIN,hi=INT64_MAX;
    for(I p=0;p<l;++p) hi=std::min(hi, (160*K0*30*(h[l]-h[p]))/(l-p));
    for(I p=l+1;p<=1680;++p) lo=std::max(lo, (160*K0*30*(h[p]-h[l])+p-l-1)/(p-l));
    if(lo<=hi) intervals.push_back({lo,hi,l});
  }
  assert(intervals.front().from==INT64_MIN && intervals.back().through==INT64_MAX);
  for(size_t i=1;i<intervals.size();i++) {
    assert(intervals[i].from>=intervals[i-1].from);
    assert(intervals[i].through>=intervals[i-1].through);
    assert(intervals[i].from<=intervals[i-1].through+1);
  }
  std::cout << "Integer-price supporting intervals " << intervals.size() << std::endl;
  Grid g(K0,M0,30,"../h.txt");
  for(I j=0;j<=3;j++) for(I t=0;t<T;t++)
    assert(g.f[j*T+t]==(j==0?0:std::max(-j*scale0, (t-R0)*scale0/M0)));
  I checks=0,minGap=INT64_MAX,minD=INT64_MAX, minSlope=scale0,maxSlope=0;
  std::ofstream mesh("levels.txt");
  for(I i=0;i<K0;++i) {
    auto start=g.f;
    g.advance(i);
    for(I e=0;e<=1;e++){
      const auto& layer=(e==0?start:g.f);
      I level=i+e;
      if(e==0 || level==K0){
        if(level<=4 || (level>=4498 && level<=4502) || level>=K0-4 || level%571<=2){
          mesh<<level;
          for(auto a:layer)mesh<<' '<<a;
          mesh<<'\n';
        }
      }
      assert(std::all_of(layer.begin(),layer.begin()+T,[](I v){return v==0;}));
      for(I j=1;j<=3;++j) for(I t=0;t<T;t++){
        I s=j*T+t;
        I D=layer[s]-layer[s-T];
        assert(D>=-2*scale0); minD=std::min(minD,D);
        for(I w:{t==0?0:M0*(layer[s]-layer[s-1]), t==T-1?scale0:M0*(layer[s+1]-layer[s])}){
          assert(w>=0 && w<=scale0);
          minSlope=std::min(minSlope,w);maxSlope=std::max(maxSlope,w);
          I price=2*K0*D + (2*std::max<I>(0,level-1)-K0)*w;
          auto it=std::lower_bound(intervals.begin(),intervals.end(),price,
                 [](const interval &a, I v){return a.through<v;});
          assert(it!=intervals.end() && it->from<=price && price<=it->through);
          I l=it->idx;
          __int128 lhs=__int128(g.f[s]-start[s])*160*K0*K0;
          __int128 rhs=__int128(30)*h[l]*160*K0-__int128(2*K0)*l*D+
             __int128(w)*(80*K0*(3-2*j)+(K0-2*std::max<I>(0,level-1))*l);
          assert(lhs>=rhs);
          if (lhs-rhs<minGap)minGap=I(lhs-rhs);
          ++checks;
        }
      }
    }
  }
  std::cout<<"checks "<<checks<<" minGap "<<minGap<<" minD "<<minD<<" slopes "<<minSlope<<" to "<<maxSlope
    <<" root "<<g.f[3*T+R0]<<" residual "<<g.maxex<<" total "<<g.total<<std::endl;
  assert(g.f[3*T+R0]==29970983151LL);
}
