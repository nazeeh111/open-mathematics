// Check every stored coordinate against a second forward sweep.
// Reuse the graph, the proper-domain function and the update plans,
// but keep all 256 entries in memory. Use a clean maximum at each
// budget. No skip for unchanged inputs and no compressed source index.
#define SEAM_CHECK_ONLY
#include "seam-blocks.cpp"
#undef SEAM_CHECK_ONLY

namespace audit {

void example(){
    int code=(7<<8)+133;
    assert(member[code][126]==124);
    int located=0;
    // One layer with a swap on 0,1 and a 5-cycle on 2,...,6.
    // A next swap on 0,7 has a term omitting it, hence domain 126.
    // This domain contains the empty filter and the 5-cycle.
    for(int i:starts[7]){
        auto&n=graph[i];
        if(n.birth!=7||n.code!=code||n.raw.u[3]!=2)continue;
        Values v=read_v(i,7);
        assert(v.u[126]==1 && v.u[124]==2);
        bool plan=false;
        for(auto&e:actions(code))if(e.units==2)
            for(auto&p:e.plans)if(p.dst==255&&p.num==2&&p.src[0]==126)plan=true;
        assert(plan);
        located++;
    }
    printf("source example %d\n",located);
    assert(located);
    // After the swap, the old first group has lost a man. The
    // remaining singleton and the 5-cycle have new mask 252.
    Key goal;
    for(int x:{13,2,0,1,0,3,1,2,7,1,4})goal+=char(x);
    int hits=0;
    for(int id=0;id<int(graph.size());id++)if(graph[id].key==goal){
        for(int w:{9,54,55,56}){
            int value=partial::vector_at(id,w).u[252];
            printf("destination %d %d\n",w,value);
            assert(value>=2);
        }
        hits++;
    }
    assert(hits==1);
}

void verify(){
    vector<Values> ring[9];
    for(auto&list:ring)list.resize(graph.size());
    long long updates=0,domains=0,stored=0;
    for(int w=0;w<=56;w++){
        long long reached=0;
        int peak=0;
        for(int j=0;j<int(graph.size());j++){
            const auto&n=graph[j];if(n.birth>w)continue;
            auto&v=ring[w%9][j];v=Values{};
            if(j==0)v.u[255]=1;
            for(const auto&arc:n.in){
                const auto&b=graph[arc.index];
                const auto&action=cache[b.code][arc.action];
                int d=w-action.units;
                if(d<b.birth)continue;
                updates++;
                const auto&src=ring[d%9][arc.index];
                for(const auto&p:action.plans){
                    int sum=0;
                    for(int a=0;a<p.num;a++)sum+=src.u[p.src[a]];
                    assert(sum<=65535);
                    if(v.u[p.dst]<sum)v.u[p.dst]=sum;
                }
            }
            finish(n.code,n.key,v);
            auto packed=partial::vector_at(j,w);
            for(int m=0;m<256;m++){
                // Independently scan the most recent groups in descending order.
                int keep=0,last=256;
                for(int g=n.code&255;g;){
                    int first=1<<(31-__builtin_clz(unsigned(g))),group=last-first;
                    if((m&group)==group)keep|=group;
                    last=first;
                    g^=first;
                }
                assert(member[n.code][m]==keep);
                assert(v.u[m]==packed.u[keep]);
                stored+=m==keep && card(m)>=5;
                domains++;
            }
            reached++;
            peak=max(peak,int(v.u[255]));
        }
        printf("all %d %lld %d %lld %lld %lld\n",w,reached,peak,updates,domains,stored);
        fflush(stdout);
    }
}
}
int main(){
    partial::low_domains();
    graphs();build();prepare_small();
    partial::final_budgets();
    audit::example();
    audit::verify();
    puts("all domains agree");
    return 0;
}
