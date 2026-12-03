// Applied after the changed old swaps have been executed, before choosing
// the replacement pairs. Additional interposed moves only consume fresh edges.
static bool internalParticipationRoom(const State &s,int remainingAdvances) {
    int room=0;
    for(int man=0;man<8;++man){
        int available=7-__builtin_popcount(static_cast<unsigned>(s.seen[man]));
        room+=std::min(remainingAdvances,available);
    }
    return room>=4*remainingAdvances;
}
static bool internalPerfectMatching(const State &s,int changed) {
    Row matched{};
    int free=changed;
    for(int rows=changed;rows;rows&=rows-1){
        int man=__builtin_ctz(static_cast<unsigned>(rows));
        unsigned examined=0;
        auto augment=[&](auto &&self,int i)->bool{
            unsigned candidates=static_cast<unsigned>(s.fresh>>(8*i))&changed;
            unsigned newWoman=candidates&free;
            if(newWoman) {
                int w=__builtin_ctz(newWoman);free^=1<<w;matched[w]=i;
                return true;
            }
            while(candidates&~examined) {
                int w=__builtin_ctz(candidates&~examined);examined|=1U<<w;
                if(self(self,matched[w])){matched[w]=i;return true;}
            }
            return false;
        };
        if(!augment(augment,man))return false;
    }
    return true;
}
