#define main replay_main
#include "../upper.cpp"
#undef main
int main(){
  Grid grid(1800,40,60,"../h.txt");
  for (int i = 0; i <= 1800; ++i){
    if (i) grid.advance(i-1);
    for (auto val: grid.f) std::cout << val << ' ';
    std::cout << '\n';
  }
}
