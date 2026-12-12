// Independent check via ideal enumeration and available swaps.
void validate(int score,int code,int rank)const{
    int count=0;
    int marks=0,first=0,desc[28]={},support[28]={},hist[256]={};
    for(int i=0;i<length;i++){
        int x=word[i].support;
        if((marks&x)==0){marks|=x;first|=1<<i;}
        for(int j=0;j<i;++j)if(x&word[j].support)desc[i]|=desc[j]|(1<<j);
        if(!(first&(1<<i)))support[i]=x;
    }
    std::vector<int> heads,depth;
    auto visit=[&](auto &&self,int i,int chosen,int active,int used,int markset)->void{
        if(i==length){
            ++count;
            if(markset==255)++hist[used];
            int ready=0;
            for(int j=0;j<length;++j)
                if(!(chosen&(1<<j)) && !(desc[j]&~chosen) && word[j].n==2)ready|=word[j].support;
            if(ready==255)heads.push_back(chosen);
            return;
        }
        self(self,i+1,chosen,active,used,markset);
        if(!(desc[i]&~chosen))self(self,i+1,chosen|(1<<i),active|word[i].support,used|support[i],markset|(support[i]?0:word[i].support));
    };
    visit(visit,0,0,0,0,0);
    assert(count==score);
    int r=-1;
    std::sort(heads.begin(),heads.end());
    for(int i=0;i<(int)heads.size();++i){
        int d=0;
        for(int j=0;j<i;++j)if(!(heads[j]&~heads[i]))d=std::max(d,depth[j]+1);
        depth.push_back(d);r=std::max(r,d);
    }
    assert(r==rank);
    std::vector<int> vals;
    for(int a:{3,12,48,192})for(int b:{3,12,48,192})if(a<b){
        int v=0;
        for(int x=1;x<256;++x)if(!(x&~(a|b)))v+=hist[x];
        vals.push_back(v);
    }
    std::sort(vals.begin(),vals.end());
    int val=0;for(int x:vals)val=val*10+x;
    assert(code==val);
}
