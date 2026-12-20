// Independent tests of the action orbits, small filter records and
// two-person height bounds. Run with the two sorted lists produced
// by bridge-cones.cpp. No random seed or package input is needed.
#define main cone_program
#include "bridge-cones.cpp"
#undef main
#include <map>
#include <iostream>
#include <fstream>
#include <random>
using Parts=vector<int>;
using Signature=vector<Parts>;
using Lookup=map<Signature,int>;

// Generate all raw layers without ordering by old group or event size.
void all_layers(int free,Parts&events,vector<Parts>&out){
    if(!free){
        if(!events.empty())out.push_back(events);
        return;
    }
    int bit=free&-free;
    free^=bit;
    all_layers(free,events,out);
    for(int s=free;s;s=(s-1)&free){
        events.push_back(s|bit);
        all_layers(free^s,events,out);
        events.pop_back();
    }
}
Parts groups_of(int code){
    Parts b;
    for(int i=0;i<width;i++){
        if(code&(1<<i))b.push_back(0);
        b.back()+=1<<i;
    }
    return b;
}
Parts profile_of(int event,const Parts&old){
    Parts p;
    for(int g:old)p.push_back(card(event&g));
    return p;
}
Signature signature(const Parts&events,const Parts&old){
    Signature z;
    for(int s:events)z.push_back(profile_of(s,old));
    sort(z.begin(),z.end());
    return z;
}
map<int,int> from_action(const Action&e){
    map<int,int> out;
    for(int i=1;i<=full;i*=2)out[e.forced[i]]|=i;
    return out;
}

long long count_raw,count_orbits,count_plans;
Lookup check_actions(int code,const vector<Parts>&raw){
    Parts old=groups_of(code);
    int newest=(1<<(code>>8))-1;
    set<Signature> need;
    for(const auto&v:raw){
        if(any_of(v.begin(),v.end(),[&](int s){return !(s&newest);}))continue;
        need.insert(signature(v,old));
        count_raw++;
    }
    Lookup got;
    const auto&ops=actions(code);
    for(int idx=0;idx<int(ops.size());idx++){
        const auto&e=ops[idx];
        auto image=from_action(e);
        int used=0,moved=0;
        Parts events;
        for(auto [a,b]:image){
            assert(!(used&a)&&a<=full&&card(a)==card(b));
            used|=a;
            if(card(a)>=2){
                assert(b&newest);
                events.push_back(b);
                moved+=card(b);
            }
        }
        assert(used==full&&moved==e.units);
        auto sig=signature(events,old);
        assert(need.erase(sig)==1);
        assert(got.emplace(sig,idx).second);
        count_orbits++;

        auto next=groups_of(e.groups);
        Parts pull;
        for(int g:next){
            int x=0;
            for(auto [a,b]:image)if(a&g){
                assert((a&g)==a);
                x|=b;
            }
            pull.push_back(x);
        }
        // The new groups are the event supports, followed by all
        // nonempty remainders in the old order.
        int support=0;
        for(int s:events)support|=s;
        Parts expected=events;
        for(int a:old)if(a&~support)expected.push_back(a&~support);
        assert(pull==expected);

        set<int> domains;
        for(int d=0;d<=full;d++){
            if(card(d)<5)continue;
            if(all_of(next.begin(),next.end(),[&](int a){return (a&d)==a||!(a&d);}))
                domains.insert(d);
        }
        for(const Plan&p:e.plans){
            count_plans++;
            assert(domains.erase(p.dst)==1);
            Parts sets{0};
            for(int j=0;j<int(next.size());j++)if(next[j]&p.dst){
                int m=sets.size();
                if(j<int(events.size()))sets.insert(sets.end(),m,0);
                for(int k=0;k<m;k++){
                    if(j<int(events.size()))sets[k+m]=sets[k];
                    sets[k]|=pull[j];
                }
            }
            Parts src(p.src,p.src+p.num);
            sort(src.begin(),src.end());sort(sets.begin(),sets.end());
            assert(sets==src);
        }
        assert(domains.empty());
    }
    assert(need.empty());
    return got;
}
map<int,Lookup> maps7;
void all_actions(){
    for(width=5;width<=8;width++){
        full=(1<<width)-1;
        int codes=0;
        count_raw=count_orbits=count_plans=0;
        for(auto&v:cache)vector<Action>().swap(v);
        vector<Parts> raw;
        Parts L;all_layers(full,L,raw);
        for(int bits=1;bits<=full;bits+=2){
            int k=bits|((1<<width)&255),s=0;
            auto groups=groups_of(k);
            for(int a:groups){
                if(card(a)<2)break;
                ++codes;
                s+=card(a);
                int c=k+256*s;
                auto tab=check_actions(c,raw);
                if(width==7)maps7[c]=std::move(tab);
            }
        }
        cout<<"width "<<width<<" codes "<<codes<<" raw "<<count_raw
            <<" orbits "<<count_orbits<<" plans "<<count_plans<<endl;
    }
}

struct History {
    vector<Parts> order;
    Parts pos{0,1,2,3,4,5,6},p=pos;
    int men[7]{},women[7]{},seen[7]{1,2,4,8,16,32,64};
    void perform(const Parts&e){
        auto was=p;
        for(int t=0;t<int(e.size());t++){
            int a=e[t],b=was[e[(t+1)%e.size()]];
            assert(!(seen[a]>>b&1));
            p[a]=b;seen[a]|=1<<b;
            men[a]++;women[b]++;
        }
        order.push_back(e);
    }
    int mask(const Parts&e)const{
        int z=0;
        for(int i:e)z|=1<<pos[i];
        return z;
    }
};

long long verified_steps,verified_filters;
void verify_word(const vector<Parts>&word){
    // Recover the levels of the event order using shared-line heights.
    vector<vector<Parts>> layers;
    int when[7]{};
    for(const Parts&e:word){
        int t=0;
        for(int i:e)t=max(t,when[i]);
        for(int i:e)when[i]=t+1;
        if(t==int(layers.size()))layers.emplace_back();
        layers.at(t).push_back(e);
    }

    History f;
    Key key("\201\7\0\1\0",5);
    Values v{};
    for(int i=0;i<128;i++)v.u[i]=1;
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)v.tr[i][j]=1;
    for(auto&layer:layers){
        ++verified_steps;
        int code=Byte(key[0])+256*Byte(key[1]);
        Parts old=groups_of(code),moves;
        for(auto&e:layer)moves.push_back(f.mask(e));
        int action=maps7.at(code).at(signature(moves,old));
        const auto&e=actions(code).at(action);
        map<Parts,Parts> outputs;
        for(auto [a,b]:from_action(e))if(card(a)>1)
            outputs[profile_of(b,old)].push_back(a);
        // Within each group use an arbitrary bijection to the new labels.
        auto next=f.pos;
        int moved=0;
        auto assign=[&](int before,int after){
            for(int i=0;i<7;i++)if(before>>f.pos[i]&1){
                assert(after);
                next[i]=__builtin_ctz(after);after&=after-1;
            }
            assert(!after);
        };
        for(int m:moves){
            auto&out=outputs.at(profile_of(m,old));
            assert(!out.empty());
            assign(m,out.back());
            out.pop_back();
            moved|=m;
        }
        auto groups=groups_of(e.groups);
        int z=layer.size();
        for(int a:old)if(a&~moved)assign(a&~moved,groups.at(z++));
        assert(z==int(groups.size()));
        f.pos=next;
        for(auto&x:layer)f.perform(x);
        assert(f.mask(Parts{0,1,2,3,4,5,6})==127);

        assert(advance(key,e));
        key=dst;
        assert(exact4(key,e.groups));
        Values h{};
        updateH(v,h,e);
        for(int i=0;i<7;i++){
            int a=f.pos[i];
            assert(h.priv[a]>=f.men[i]+f.women[f.p[i]]);
            for(int j=0;j<7;j++)if(!(f.seen[i]>>f.p[j]&1)){
                int b=f.pos[j];
                assert(h.tr[max(a,b)][min(a,b)]>f.men[i]+f.women[f.p[j]]);
            }
        }

        // Enumerate filters as complements of all possible line prefixes.
        int num[128]{},cost[128]{},sub[128]{};
        auto visit=[&](auto&&self,int t,int blocked,int mass)->void{
            if(t==int(f.order.size())){
                ++verified_filters;
                ++num[blocked];cost[blocked]=max(cost[blocked],mass);
                for(int W=blocked;W<=127;W=(W+1)|blocked)++sub[W];
                return;
            }
            int m=f.mask(f.order[t]);
            if(!(m&blocked))self(self,t+1,blocked,mass);
            self(self,t+1,blocked|m,mass+card(m));
        };
        visit(visit,0,0,0);
        size_t at=2;
        for(int d=0;d<128;d++){
            h.u[d]=sub[d];
            if(card(d)<=4&&num[d]){
                assert(Byte(key.at(at))==d&&Byte(key.at(at+1))==num[d]);
                assert(Byte(key.at(at+2))==cost[d]);at+=3;
            }
        }
        assert(at==key.size());
        for(auto&r:e.plans){
            int sum=0;
            for(int j=0;j<r.num;j++)sum+=v.u[r.src[j]];
            assert(sum==sub[r.dst]);
        }
        v=h;
    }
}
void words(){
    for(auto&v:cache)vector<Action>().swap(v);
    match4(Q4{0,1,2,3},Q4{1,2,4,8},Vec4{1},Vec4{},Q4{0,0,0,0},1);
    width=7;full=127;
    mt19937 rng(81271);
    for(int test=0;test<2500;test++){
        History h;
        for(;;){
            bool moved=false;
            for(int r=0;r<150&&!moved;r++){
                Parts m{0,1,2,3,4,5,6};
                for(int i=6;i>0;i--)swap(m[i],m[rng()%(i+1)]);
                m.resize(r%3?2:2+rng()%6);
                bool pass=true;
                for(size_t t=0;t<m.size();t++)
                    if(h.seen[m[t]]>>h.p[m[(t+1)%m.size()]]&1)pass=false;
                if(!pass)continue;
                h.perform(m);moved=true;
            }
            if(!moved)break;
        }
        verify_word(h.order);
    }
    cout<<"sampled words 2500 layers "<<verified_steps
        <<" filters "<<verified_filters<<endl;
}

// A separate evaluation of the sorted vectors for the common boundary.
// For each pair record its upper score at its largest allowed middle
// cost, then take suffix maxima.
void prices(const char*filename){
    ifstream in(filename);
    assert(in);
    vector<array<int,34>> F[2];
    int side;
    while(in>>side){
        assert(side==0||side==1);
        array<int,34> z;
        for(int&v:z){in>>v;assert(in&&v>=0);}
        for(int i:{3,19}){
            assert(is_sorted(z.begin()+i,z.begin()+i+5,greater<int>()));
            assert(is_sorted(z.begin()+i+5,z.begin()+i+15,greater<int>()));
        }
        F[side].push_back(z);
    }
    assert(in.eof()&&F[0].size()==1311&&F[1].size()==2975);
    int score_by_room[21]{};
    long long count=0;
    for(auto&v:F[1])for(auto&u:F[0]){
        int q=u[0]+v[0];
        if(q>54||q-42>u[1]||q-42>v[1])continue;
        ++count;
        int h=u[2]+v[2]-1;
        for(int i=33;i>=3;--i)h+=v[i]*u[i];
        int r=20;
        while(r>=0&&(r+u[0]>37||2*u[0]+r>54||
                2*u[0]+r-42>v[1]||2*u[0]+r-42>u[1]))--r;
        if(r>=0)score_by_room[r]=max(score_by_room[r],h);
    }
    assert(count==3061538);
    cout<<"admitted pairs "<<count<<" upper bounds";
    int best=0;
    for(int r=20;r>=0;r--){
        best=max(best,score_by_room[r]);
        assert(best==(r>=18?209:r>=15?215:r>=11?226:r>=7?230:236));
        if(!r||r==7||r==11||r==15||r==18)cout<<" "<<r<<"="<<best;
    }
    cout<<endl;
}

int main(int argc,char**argv){
    assert(argc==2);
    prices(argv[1]);
    all_actions();
    words();
    cout<<"all audits passed"<<endl;
}
