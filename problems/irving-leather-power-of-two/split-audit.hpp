// Additional tests for split-layers.cpp, compiled with -DCHECK_MAPS.
// Independent count with ordered columns: choose one row at a time
// by distributing its degree over the residual column capacities.
namespace audit {
struct Count {
    int x,y;
    using D=array<int,8>;
    // Place the triples on the left first. A bit of locked records that
    // a triple on the right has been reached from a triple on the left.
    map<pair<D,int>,U> memo;
    U row(D& free,int i,int locked) {
        if(i<0) {
            assert(accumulate(free.begin(),free.end(),0)==0);
            return 1;
        }
        auto key=make_pair(free,locked);
        auto it=memo.find(key);
        if(it!=memo.end())return it->second;
        U v=put(free,i,0,pt[x][i],locked,false);
        memo[key]=v;
        return v;
    }
    U put(D& free,int i,int j,int k,int locked,bool doubled) {
        if(k==0)return row(free,i-1,locked);
        if(j==dim(y))return 0;
        U v=0;
        int h=pt[x][i],b=pt[y][j], limit=min(k,free[j]);
        if(h==2 && (b==2||(locked>>j&1)))limit=min(limit,1);
        // Columns of size two precede all columns of size three.
        if(doubled && b==3)limit=0;
        for(int a=0;a<=limit;a++){
            free[j]-=a;
            int bits=locked;
            if(h==3&&b==3&&a)bits|=1<<j;
            v+=put(free,i,j+1,k-a,bits,doubled||(b==2&&a==2));
            free[j]+=a;
        }
        return v;
    }
    U count(int i,int j){
        x=i;y=j;memo.clear();D free{};
        copy(pt[j].begin(),pt[j].end(),free.begin());
        return row(free,dim(i)-1,0);
    }
};
int fact(int n) {
    int v=1;for(int i=1;i<=n;i++)v*=i;return v;
}
vector<set<R>> groups;
// Check every permutation, its action on the isolated sets and the
// decomposition of the group used for folding.
void group(int id){
    const Shape&q=shapes[id];
    int t=q.t;auto&G=groups[id];
    for(int j:q.all) {
        const Perm&p=perms[t][j];
        assert(G.insert(p.row).second);
        for(int i=0;i<=full(t);i++){
            assert(q.cost[i]==q.cost[p.map[i]]);
            assert(q.weight[i]==q.weight[p.map[i]]);
        }
    }
    assert(G.size()==q.inn.size()*q.out.size());
    set<R> compositions;
    for(int h:q.inn){
        auto&a=perms[t][h];
        for(int v:q.sets)assert(a.map[v]==v);
        for(int g:q.out){
            auto&b=perms[t][g];R z{};
            for(int j=0;j<dim(t);j++)z[j]=b.row[a.row[j]];
            assert(compositions.insert(z).second);
        }
    }
    assert(G==compositions);
    for(int v=1;v<=full(t);v++){
        int w=0;
        for(int a=0;a<dim(t);a++)if(v>>a&1)w+=pt[t][a];
        assert(q.weight[v]==w);
        bool store=w>=3 && (w<8 || (w==8 && v<(v^full(t)))) && q.cost[v]==w;
        assert(store==(find(q.sets.begin(),q.sets.end(),v)!=q.sets.end()));
        if(w==8)assert(q.cost[v]==q.cost[v^full(t)]);
    }
}
U arc(int x,int h){
    const Arc&g=edges[x][h];
    const Shape&q=shapes[g.typ];
    int y=q.t;
    Key ordered=g.order;
    sort(ordered.begin(),ordered.end(),greater<int>());
    int num2=count(pt[y].begin(),pt[y].end(),2);
    int multiplicity=fact(num2)*fact(dim(y)-num2);
    for(int a=0,b=0;a<dim(y);a=b){
        while(b<dim(y)&&ordered[a]==ordered[b])++b;
        multiplicity/=fact(b-a);
    }
    sort(ordered.begin(),ordered.begin()+dim(y));
    assert(indexOf[x].at(ordered)==h);
    int n[8]{};
    int right[8][3]{},left[8][3]{};
    for(int i=0;i<dim(x);i++)for(int j=0;j<dim(y);j++){
        int v=c(g.order[j],i);
        if(pt[x][i]==2&&pt[y][j]==2)assert(v<=1);
        for(int r=0;r<v;r++){
            assert(n[i]<pt[x][i]);
            right[i][n[i]++]=1<<j;
        }
    }
    for(int i=0;i<dim(x);i++)assert(n[i]==pt[x][i]);
    for(int j=0;j<dim(y);j++){
        int count=0;
        for(int i=0;i<dim(x);i++)
            for(int k=0;k<3;++k)if(right[i][k]==(1<<j)){
                assert(count<pt[y][j]);left[j][count++]=1<<i;
            }
        assert(count==pt[y][j]);
    }
    vector<int> inputTies,outputTies;
    for(int i=0;i<dim(x);++i)if(pt[x][i]==3){
        for(int j=0;j<dim(y);++j)if(pt[y][j]==2&&c(g.order[j],i)==2){
            int endpoints=right[i][0]|right[i][1]|right[i][2];
            for(int r=endpoints;r;r&=r-1)assert(pt[y][lo(r)]==2);
            assert(pc(endpoints)==2);
            outputTies.push_back(endpoints);
        }
    }
    for(int j=0;j<dim(y);++j)if(pt[y][j]==3){
        for(int i=0;i<dim(x);++i)if(pt[x][i]==2&&c(g.order[j],i)==2){
            int endpoints=left[j][0]|left[j][1]|left[j][2];
            for(int r=endpoints;r;r&=r-1)assert(pt[x][lo(r)]==2);
            assert(pc(endpoints)==2);
            inputTies.push_back(endpoints);
        }
    }
    // For a cyclic row with two or three strands the internal count
    // equals the number of consecutive selected incidences, cyclically.
    for(int v=0;v<=full(y);v++){
        int demand=0,cost=0;
        for(int i=0;i<dim(x);i++){
            bool a=right[i][0]&v,b=right[i][1]&v,d=right[i][2]&v;
            if(a||b||d)demand|=1<<i;
            cost+=right[i][2]?(a*b+a*d+b*d):(2*a*b);
        }
        // Compute the transitive closure by iteration rather than
        // using individual rows and a matrix transitive closure.
        int prior;
        do{
            prior=demand;
            for(int a:inputTies)if(demand&a)demand|=a;
        }while(prior!=demand);
        for(int a:outputTies)if((v&a)&&(v&a)!=a)demand=255;
        assert(demand==g.need[v]);
        if(cost==q.weight[v]) {
            int chosen=0;
            for(int i=0;i<dim(x);i++)if(g.need[v]>>i&1)chosen+=pt[x][i];
            assert(chosen==cost);
        }
        assert(q.cost[v]<=cost);
        assert((q.cost[v]==q.weight[v])==(cost==q.weight[v]));
    }
    for(int v=0;v<=full(x);v++){
        int cost=0;
        for(int j=0;j<dim(y);j++){
            bool a=left[j][0]&v,b=left[j][1]&v,d=left[j][2]&v;
            cost+=left[j][2]?(a*b+a*d+b*d):(2*a*b);
        }
        assert(cost==g.internal(v));
    }
    return multiplicity;
}
}

void verify_tables(){
    audit::groups.resize(shapes.size());
    set<int> used;
    for(const auto&g:edges)for(const Arc&e:g)used.insert(e.typ);
    for(int i:used)audit::group(i);
    for(int x=0;x<3;x++){
        U count[3]{};
        for(int h=0;h<int(edges[x].size());++h){
            int y=shapes[edges[x][h].typ].t;
            count[y]+=audit::arc(x,h);
        }
        for(int y=0;y<3;y++){
            assert(audit::Count{}.count(x,y)==count[y]);
            printf("ordered %d -> %d  %llu\n",x,y,count[y]);fflush(stdout);
        }
    }
}

// Reconstruct an explicit output permutation for each omitted matrix.
void verify_move(int x,int j,int h,int k){
    const Perm&p=perms[x][j];
    const Arc&a=edges[x][h],&b=edges[x][k];
    int y=shapes[a.typ].t;
    int seen=0;
    R order{};
    for(int r=0;r<dim(y);r++){
        int code=0;
        for(int i=0;i<dim(x);++i)code|=c(a.order[r],i)<<(2*p.row[i]);
        int u=0;
        while(u<dim(y)&&((seen>>u&1)||b.order[u]!=code))u++;
        assert(u<dim(y));order[r]=u;
        seen|=1<<u;
    }
    assert(audit::groups[a.typ].count(order)==1);
}
// Test the age map independently of the order of successive lookups.
// An earlier experimental inverse pass reused a long key for a shorter
// one without clearing the unused coordinates. Exercise every action
// with poisoned output bytes and compare the entire resulting key.
void verify_actions(){
    U nact=0,ok=0,shorter=0,empty=0;
    for(int j=0;j<int(shapes.size());j++){
        const auto&q=shapes[j];
        for(auto&h:go[j]){
            nact++;
            auto&g=edges[q.t][h.e];
            auto&n=shapes[g.typ];
            for(int i=0;i<(int)q.sets.size();i++)assert(h.leave[i]==g.internal(q.sets[i]));
            Ages src{};
            fill_n(src.begin(),q.sets.size(),B(32));
            State want;want.typ=g.typ;
            bool legal=true;
            for(int i=0;i<(int)q.sets.size();i++){
                int w=q.weight[q.sets[i]];
                if(2*w+h.leave[i]>w*(w-1))legal=false;
            }
            for(int i=0;i<(int)n.sets.size();i++){
                int v=n.sets[i],s=0,w=n.weight[v];
                for(int u=v;u;u&=u-1)s|=g.cols[lo(u)];
                assert(s==g.need[v]);
                assert(q.weight[s]==w);
                if(w==8)s=min(s,full(q.t)^s);
                auto it=find(q.sets.begin(),q.sets.end(),s);
                bool same=it!=q.sets.end();
                int a=same?int(it-q.sets.begin()):32+q.cost[s];
                assert(h.from[i]==a);
                int L=same?3:2,c=same?0:q.cost[s];
                want.age[i]=16*L+c;
                if(w*L+c>w*(w-1))legal=false;
            }
            State actual{-1};
            actual.age.fill(253);
            assert(h(q,src,actual)==legal);
            if(legal){
                assert(actual.typ==want.typ && actual.age==want.age);
                ok++;
                shorter+=n.sets.size()<q.sets.size();
                empty+=n.sets.empty();
            }
        }
    }
    assert(0<shorter && 0<empty);
    printf("actions %llu accepted %llu shorter %llu empty %llu\n",nact,ok,shorter,empty);
}
