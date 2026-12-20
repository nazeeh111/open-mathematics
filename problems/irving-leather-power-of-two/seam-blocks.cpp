// Partial crossing at sixteen. On one half there are two to five
// active positions. This file uses the same small-domain transfer
// as bridge-gram.cpp and extends its budgets to 55 and 56.
// Build as C++20 with assertions enabled.
/*
Based on code/gram.cpp from Tohid Atashbar's The Cost of a Missing
Stable Pair, revision fd49202220486f0ab53c4bd7c5f66478db7ed565.
Copyright (c) 2026 Tohid Atashbar

MIT License

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
*/
#define main gram_program
#include "bridge-gram.cpp"
#undef main

namespace partial {

int square(int x){assert(0<=x&&x<=268);return x*x;}
constexpr int bound8[]={
 1,1,2,2,4,4,8,8,16,16,20,20,28,28,36,36,49,49,56,56,70,70,80,80,
 100,100,104,104,112,112,119,119,133,133,140,140,154,154,164,164,
 184,184,188,188,196,196,203,203,217,217,224,224,238,238,248,248,268
};
constexpr int bound6[]={
 1,1,2,2,4,4,8,8,10,10,14,14,18,18,20,20,24,24,28,28,30,30,34,34,38,38,40,40,44,44,48
};

// For histories with one maximal event record cumulative counts of
// nonempty filters on at most k labels. The maximal event must lie
// alone in the last layer and be contained in every nonempty filter.
// These are only necessary tests.
int cumulative[6][31][7];
void record(const Key&key,const Values&v,int w){
    if(width>6)return;
    int c=Byte(key[1]);
    if(c<=1||(Byte(key[0])&((1<<c)-2)))return;
    int tail=(1<<c)-1;
    int high[7]={};
    for(int j=2;j<int(key.size());j+=3){
       int m=Byte(key[j]);
       if(!m)continue;
       if((m&tail)!=tail)return;
       for(int k=card(m);k<=width;k++)high[k]+=Byte(key[j+1]);
    }
    if(width==6){
       int a=high[4];
       for(int i=1;i<64;i*=2)a+=max(int(v.u[63^i])-1,0);
       // Each support of size s occurs 6-s times in the six domains.
       for(int j=2;j<int(key.size());j+=3){
          int m=Byte(key[j]);
          if(m)a-=(6-card(m))*Byte(key[j+1]);
       }
       high[5]=max(high[4],a);
    }
    high[width]=v.u[full]-1;
    auto &e=cumulative[width-1][w];
    for(int d=2;d<=width;d++)e[d]=max(e[d],min(high[d],high[width]));
}
void low_domains(){
    for(int d=2;d<=7;d++){
        select_width(d);
        int prior=0;
        level[0][start_key()].u[full]=1;
        for(int t=0;t<=d*(d-1);t++){
            for(auto&[k,v]:level[t]){
                int c=header(k);
                close(c);finish(c,k,v);
                record(k,v,t);
                prior=max(prior,int(v.u[full]));
                if(t+2>d*(d-1))continue;
                for(const auto&e:actions(c)){
                    if(t+e.units>d*(d-1)||!advance(k,e))continue;
                    auto&next=level[t+e.units][dst];
                    for(const auto&p:e.plans){
                        int score=0;
                        for(int j=0;j<p.num;j++)score+=v.u[p.src[j]];
                        assert(score<=65535);
                        next.u[p.dst]=max(score,int(next.u[p.dst]));
                    }
                }
            }
            if(d==6)assert(prior<=bound6[t]);
            printf("small %d %d %zu %d\n",d,t,level[t].size(),prior);
            Table().swap(level[t]);
        }
        if(d<=6)for(int w=1;w<=d*(d-1);w++){
            auto&x=cumulative[d-1][w];
            for(int z=2;z<=d;z++){
               x[z]=max(x[z],cumulative[d-1][w-1][z]);
               assert(x[z]>=x[z-1]);
            }
            printf("unique %d %d",d,w);
            for(int z=2;z<=d;z++)printf(" %d",x[z]);
            puts("");
        }
        fflush(stdout);
    }
}

vector<Values> last[2];
void final_budgets(){
    // All source states of either extra layer occur by budget 54.
    // Every key occurs early enough that the whole action list was used.
    for(int w:{55,56}){
        int top=0;
        long long reduced=0,strict=0;
        last[w-55].reserve(graph.size());
        for(int id=0;id<int(graph.size());id++){
            const auto&n=graph[id];
            assert(n.birth+8<=54);
            Values v{};
            if(id==0)v=read_v(0,54);
            for(auto &l:n.in){
                auto&b=graph[l.index];
                auto u=read_v(l.index,w-(n.code>>8));
                for(auto &p:cache[b.code][l.action].plans){
                   int s=0;
                   // read_v restores large entries only at unions of
                   // groups. Reduce the argument in the predecessor.
                   for(int i=0;i<p.num;i++){
                       int x=p.src[i],y=member[b.code][x];
                       reduced+=x!=y;
                       strict+=u.u[x]<u.u[y];
                       s+=u.u[y];
                   }
                   assert(s<=65535);
                   v.u[p.dst]=max<int>(v.u[p.dst],s);
                }
            }
            finish(n.code,n.key,v);
            auto previous=w==55 ? read_v(id,54):last[0][id];
            for(int d:n.coords)assert(previous.u[d]<=v.u[d]);
            top=max(top,int(v.u[255]));
            // The cap at 55 also follows from Atashbar's missing-pair bound.
            if(w==55)v.u[255]=min<int>(248,v.u[255]);
            assert(v.u[255]<=bound8[w]);
            last[w-55].push_back(v);
        }
        assert(strict>0);
        printf("closure %d %lld %lld\n",w,reduced,strict);
        printf("last %d raw %d used %d\n",w,top,min(top,bound8[w]));
        fflush(stdout);
    }
    for(const auto&n:graph){
        for(int w=n.birth;w<=54;w++){
            int i=(w+1-n.birth)*int(n.coords.size())-1;
            assert(n.archive[i]<=bound8[w]);
        }
    }
}
Values vector_at(int id,int w){
    assert(w<=56);
    if(w<=54)return read_v(id,w);
    return last[w-55][id];
}

int budget_pair(int total,int each){
    int top=0;
    for(int i=0;i<=min(total,each);i++)
        top=max(top,square(bound8[i])+square(bound8[min(total-i,each)]));
    return top;
}
void two(){
    int top=0;
    for(int k=0;k<=30;k++){
        int z=budget_pair(70+k,56)+budget_pair(min(70+k,98-k),54);
        top=max(top,z);
    }
    printf("two %d\n",top);
    assert(top<=173040);
}
bool representative(int code,int active){
    // Within every group of equal last events take an initial segment.
    return !(active&~code&~(active<<1)&255);
}

void three(){
    // For w <= 31 use the vector at 31 and give all five idle
    // positions to the three groups. Even the largest group has
    // cost at most 30, so no further cost restriction is imposed.
    for(int w=31;w<=56;w++){
        int R=56-w,best=0;
        long long masks=0;
        for(int id=0;id<int(graph.size());id++){
            const auto&n=graph[id];if(n.birth>w)continue;
            auto v=vector_at(id,w);
            int f[256];
            for(int m=0;m<256;m++)f[m]=v.u[member[n.code][255^m]];
            for(int mask=7;mask<256;mask++)if(card(mask)==3&&representative(n.code,mask)){
                ++masks;
                int I=255-mask,i=0;
                int b[3][6]{};
                for(int j=mask;j;j&=j-1){
                    int x=j&-j;
                    int a[7]={0,f[x]};
                    for(int s=I;s;s=(s-1)&I){
                        int k=card(s)+1;
                        a[k]=max(a[k],f[x+s]);
                    }
                    for(int q=0;q<=min(R,5);q++){
                        int z=a[1];
                        auto &c=cumulative[q][min(q*(q+1),q+R)];
                        for(int k=2;k<=q+1;k++)z+=(c[k]-c[k-1])*a[k];
                        b[i][q]=square(min(z,bound8[42+2*q]));
                    }
                    i++;
                }
                int u=min(R,5);
                for(int p=0;p<=u;p++)for(int l=0;l<=u-p;l++)
                    best=max(best,square(v.u[255])+b[0][p]+b[1][l]+b[2][u-p-l]);
            }
        }
        printf("three %d %lld %d\n",w,masks,best);fflush(stdout);
        assert(best<=92016);
    }
}

}

#include "seam-middle.hpp"
#ifndef SEAM_CHECK_ONLY
int main(){
    partial::low_domains();
    graphs();build();prepare_small();
    partial::final_budgets();
    partial::two();
    partial::three();
    partial::middle::all();
    puts("verified");
    return 0;
}
#endif
