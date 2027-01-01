#pragma once
// Dilute honeycomb connectivity transfer. See notes and src/geometry.py for the embedding.
// Each ordered cut is a Motzkin word (0 vacant, 1 left, 2 right) with prescribed
// unpaired ends 3 at depth zero. No global list of walks is constructed.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Key=uint64_t;
static int symbol(Key w, int p){ return int(w>>(2*p)&3); }
static Key put(Key w,int p,int x){return w^(Key(symbol(w,p)^x)<<(2*p));}
struct Basis {
    int m; bool source; int legs; int seed;
    vector<Key> word;
    vector<vector<uint32_t>> jump;
    vector<int> roll;
    vector<int> singleton;
    static constexpr uint32_t cycle=1u<<31;
    static constexpr uint32_t mask=cycle-1;
    static constexpr uint32_t forbidden=~0u;
    void gen(Key w,int pos,int depth,int need){
        if(m-pos<depth+need) return;
        if(pos==m){word.push_back(w);return;}
        gen(w,pos+1,depth,need);
        gen(put(w,pos,1),pos+1,depth+1,need);
        if(depth) gen(put(w,pos,2),pos+1,depth-1,need);
        if(!depth&&need) gen(put(w,pos,3),pos+1,0,need-1);
    }
    Basis(int m_,int defect):m(m_),source(defect!=0),legs(defect),seed(-1){
        if(m<1||m>18) throw runtime_error("supported cut sizes are 1..18");
        gen(0,0,0,defect);
        auto N=word.size();
        unordered_map<Key,uint32_t> index;
        index.reserve(N);
        for(size_t j=0;j<N;j++)index.emplace(word[j],j);
        jump.assign(m-1,vector<uint32_t>(N));
        roll.assign(N,-1);
        if(legs<=1)for(int p=0;p<m;p++) singleton.push_back(index.at(source?put(0,p,3):0));
        if(legs<m) {
            Key initial=0;
            for(int a=0;a<legs;a++)initial=put(initial,1+(m-1-legs)/2+a,3);
            seed=index.at(initial);
        }
        for(size_t j=0;j<N;j++){
            Key w=word[j];
            int stack[20],top=0,mate[20]={};
            for(int p=0;p<m;p++){
                int a=symbol(w,p);
                if(a==1) stack[top++]=p;
                if(a==2){assert(top);int q=stack[--top];mate[q]=p;mate[p]=q;}
                if(a==3) mate[p]=-1;
            }
            if(!symbol(w,m-1))roll[j]=index.at(w<<2);
            for(int p=0;p<m-1;p++){
                int q=p+1,a=symbol(w,p),b=symbol(w,q);
                Key z=put(put(w,p,0),q,0);
                bool loop=false;
                if(!a&&!b)z=put(put(z,p,1),q,2);
                else if(!a||!b)z=put(z,a?q:p,a+b);
                else {
                    int u=mate[p],v=mate[q];
                    if(u<0&&v<0){jump[p][j]=forbidden;continue;}
                    if(u==q)loop=true;
                    else if(u<0||v<0)z=put(z,max(u,v),3);
                    else z=put(put(z,min(u,v),1),max(u,v),2);
                }
                jump[p][j]=index.at(z)|(loop?cycle:0);
            }
        }
    }
};
