#define main full_main
#include "separator-side.cpp"
#undef main
#include <thread>
#include <mutex>
#include <atomic>
int main(){
    auto bases=allBases(7,false);
    assert(bases.size()==456);
    std::atomic<int> index(0);
    std::mutex output;
    auto process=[&](){
        for(;;){
            int i=index.fetch_add(1);
            if(i>=456)return;
            // Alternate ends so the expensive parents start early.
            int j=i%2==0?455-i/2:i/2;
            Check c(7);
            c.run(bases[j]);
            std::lock_guard<std::mutex> lock(output);
            std::cout<<j;
            for(auto t:c.stats)std::cout<<" "<<t;
            std::cout<<" "<<c.bad<<std::endl;
            if(c.bad)abort();
        }
    };
    std::thread w1(process),w2(process);
    process();
    w1.join();w2.join();
}
