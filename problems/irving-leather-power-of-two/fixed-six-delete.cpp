#define FIXED_SIX_BOUNDS_LIBRARY
#include "fixed-six-bounds.cpp"
int main(int argc,char **argv) {
    int difference=argc>1?std::atoi(argv[1]):1,total=0;
    int floor=argc>2?std::atoi(argv[2]):1,count=argc>3?std::atoi(argv[3]):1000000;
    for(int w=0;w<8;++w) {
        Six graph(difference,1,0,0,-1,w);
        Screen s(graph,count);s.best=1;s.verboseWitness=false;
        std::cout<<"remove_woman "<<w<<std::endl;
        s.test(floor);
        if(!s.complete)return 2;
        total+=std::max(floor,s.best);
    }
    std::cout<<"difference "<<difference<<" deletion_upper "<<total<<std::endl;
    return 0;
}
