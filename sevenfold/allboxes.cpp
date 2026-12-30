// Search every positive integer cuboid of the same area and every grid seed.
// Input is a count followed by the lower-left coordinates of the paper cells.
// No plane folding map or list of proposed dimensions is used.
#include "box_grid.hpp"
struct Whole : Paper {
    int seeds(const Box& box){
        check(box.n==n,"area mismatch");
        vector<int> mapping(n,-1),used(n,-1);
        int total=0;
        for(int seed=0;seed<4*n;seed++){
            mapping[0]=seed;used[seed/4]=seed;bool good=true;
            for(auto [j,k,d,first]:program){
                int q=box.step(mapping[j],d);
                if(first){
                    if(used[q/4]==seed){good=false;break;}
                    used[q/4]=seed;
                    mapping[k]=q;
                }else if(mapping[k]!=q){good=false;break;}
            }
            if(good)total++;
        }
        return total;
    }
};
int main(){
    try{
        Whole P;P.read(true);
        int shapes=0,hits=0,m=P.n/2;
        for(int a=1;3*a*a<=m;a++)for(int b=a;b*(b+2*a)<=m;b++){
            if((m-a*b)%(a+b))continue;
            int c=(m-a*b)/(a+b);
            int count=P.seeds(Box({a,b,c}));
            cout<<a<<" "<<b<<" "<<c<<" "<<count<<endl;
            shapes++;hits+=(count!=0);
        }
        cout<<"Examined "<<shapes<<" boxes and "<<4LL*shapes*P.n<<" outward seeds. Accepted "<<hits<<" shapes."<<endl;
    }catch(const exception&e){cerr<<"Rejected: "<<e.what()<<endl;return 1;}
}
