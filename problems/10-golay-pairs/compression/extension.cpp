// Compile twice, once with -DROUNDING. Reuse the two independent
// enumerators above m=231, now applying the non-computational d=9 theorem.
// The two original command-line entry points are unused in these builds.
#define main original_entry
#ifdef ROUNDING
#include "rounded.cpp"
#else
#include "classes.cpp"
#endif
#undef main

int main(int argc,char** argv){
    assert(argc>=2);
    for(int i=1;i<argc;i++){
        int m=std::stoi(argv[i]);
        assert(m==233||m==241);
#ifdef ROUNDING
        Run run(m);
        for(int r=5;r<m-1;r++){
            int d=2*r+1;
            if(m%d==0)continue;
            for(int l=2;l<=r;l++)if(std::gcd(l,d)==1)run.slope(d,l);
        }
        std::cout<<"slopes "<<m<<" 2 "<<run.raw<<" "<<run.vertical
                 <<" "<<run.passed<<" "<<run.ok<<std::endl;
#else
        Counts all;
        for(int d=11;d<2*m-1;d+=2)if(m%d)
            for(int l=2;l<=(d-1)/2;l++)if(std::gcd(d,l)==1)all.test(m,d,l);
        std::cout<<"classes "<<m<<" 2 "<<all.raw<<" "<<all.vertical
                 <<" "<<all.projected<<" "<<all.hits<<std::endl;
#endif
    }
    return 0;
}
