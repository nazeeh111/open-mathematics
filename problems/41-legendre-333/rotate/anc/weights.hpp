#pragma once
#include "affine.hpp"
int code(const Pair& p){
    int c=0;
    for(int t=0;t<6;++t)c=3*c+m((t<3?p.x:p.y)[t%3]-center(t,0,p.f));
    return c;
}
struct Lists{
    Short z;
    vector<int> ids[729];
    void prep(){
        z.make();
        for(int i=0;i<int(z.pairs.size());++i)ids[code(z.pairs[i])].push_back(i);
    }
} booklet;
struct Row{
    R v[6];
    int zero[6],base[6],a[6],b[6],key;
    int recover(const Base& z,U value){
       int n=0;
       for(int t=5;t>=0;--t)for(int i=5;i>=0;--i)if(z.ix[t][i]<27){
          v[t][i]=value%3;value/=3;++n;
       }
       assert(!value&&n==27);
       key=0;
       for(int t=0;t<6;++t){
          z.info(t,v[t],base[t],a[t],b[t]);
          key=3*key+m(base[t]);zero[t]=a[t]+b[t];
       }
       return key;
    }
    bool valid(const Base& z,int h,T* goals){
       const auto& p=booklet.z.pairs[h];
       for(int t=0;t<6;++t)if(!z.fit(t,p,base[t],a[t],b[t],goals[t]))return false;
       return true;
    }
};
