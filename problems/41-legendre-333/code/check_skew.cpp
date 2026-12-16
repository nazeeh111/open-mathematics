// Independent skew lift search. The three residue classes are actual
// cyclic strings i=t+3k. Count differences of negative positions within
// each class for the first join, then restore both full sign words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=uint32_t;
using Row=array<int8_t,111>;
using Full=array<int,333>;
static void check(bool b){if(!b){cerr<<"skew sign check failed\n";exit(2);}}
static int sub(int x,int y){return (x-y+111)%111;}
struct Term{Row w;U mark;};
struct List{
    vector<Term> v;
    vector<int> steps,free;
    Row row{};
    int j0;
    bool skew;
    int sum[3];
    int phase(int j,int u){
        // Put the exception for i=t+3j at cyclic position j+37u.
        // Apply the actual multiplier on the full indices.
        int x=j0+3*(j+37*u),b=x;
        do{
           check(b%3==j0);
           int k=b/3;
           row[k]*=-1;
           if(skew)row[sub(0,k)]*=-1;
           b=b*10%333;
        }while(b!=x);
        return b;
    }
    void dfs(int h){
        if(h<int(free.size())){
            for(int p=0;p<3;p++){
                phase(free[h],p);dfs(h+1);phase(free[h],p);
            }
            return;
        }
        for(int t=0;t<3;t++){
            int c=0;for(int j=t;j<111;j+=3)c+=row[j];
            if(c!=sum[t])return;
        }
        if(skew){
           if(row[0]!=1)return;
           for(int i=1;i<111;i++)check(row[i]+row[111-i]==0);
        }
        U key=0;
        for(int s:steps){
            int c=0;
            for(int j=0;j<111;j++)c+=(row[j]<0&&row[(j+s)%111]<0);
            key=key*UINT64_C(104729)+c;
        }
        v.push_back({row,key});
    }
    void make(string in,int t,bool first,const int* p){
        j0=t;skew=first;
        check(in.size()==111);
        for(int j=0;j<3;j++)sum[j]=p[t+3*j];
        bool used[37]{};
        // The only index fixed modulo 37 satisfies t+3j=0 (mod 37).
        for(int j=0;j<37;j++)if(!used[j]){
            int idx=t+3*j;
            int a=2*(in[idx]-'0')-3;
            check(abs(a)==1||abs(a)==3);
            bool fixed=idx%37==0;
            int count=0,b=idx;
            do{
                check(b%3==t&&in[b]==in[idx]);
                int k=b/3;
                used[k]=true;
                if(skew&&!fixed){
                   used[sub(0,k)%37]=true;
                   check(in[111-b]+in[b]=='0'+'3');
                }
                for(int i=k;i<111;i+=37){
                   int c=abs(a)==3?a/3:a;
                   if(fixed)c=(sum[i%3]+60)%6==1?1:-1;
                   row[i]=c;
                   if(skew&&!fixed)row[sub(0,i)]=-c;
                }
                if(fixed&&row[k]+row[k+37]+row[k+74]!=a)return;
                count++;
                b=b*10%111;
            }while(b!=idx);
            check(count==(fixed?1:3));
            if(!fixed&&abs(a)==1)free.push_back(j);
        }
        bool seen[111]{};
        for(int s=1;s<111;s++)if(s%37&&s%3&&!seen[s]){
            steps.push_back(s);
            for(int a:{1,10,100})for(int d:{1,-1})
                seen[(111+(a*d*s%111))%111]=true;
        }
        check(steps.size()==12);
        dfs(0);
    }
};
static unsigned bin(U x,unsigned mask){
    x^=x>>29;x*=UINT64_C(0x1af39f612fb0145f);
    return unsigned(x^(x>>33))&mask;
}
struct Verify{
    List v[5];
    U goal=0;
    int parts;
    vector<V> head,prev;
    vector<U> keys;
    V mask;
    uint64_t probed=0,good=0,valid=0,solved=0,matched=0;
    void select(int m,U offset,int where[5]){
        for(int j=4;j>=0;j--)if(m>>j&1){
           where[j]=int(offset%v[j].v.size());offset/=v[j].v.size();
        }
        check(!offset);
    }
    void test(U first,U second){
        int ids[5];select(parts,first,ids);select(31^parts,second,ids);
        Full a,b;
        for(int k=0;k<111;k++){
            a[3*k]=v[0].v[ids[0]].w[k];
            a[1+3*k]=v[1].v[ids[1]].w[k];
            a[2+3*k]=-v[1].v[ids[1]].w[110-k];
            for(int j=0;j<3;j++)b[j+3*k]=v[2+j].v[ids[2+j]].w[k];
        }
        int bad=0,nonunit=0;
        for(int i=1;i<333;i++){
            int x=0;
            for(int j=0;j<333;j++)x+=a[j]*a[(j+i)%333]+b[j]*b[(j+i)%333];
            if(x!=-2){
               if(i%3==0)return;
               nonunit+=i%37==0;bad++;
            }
        }
        ++good;
        if(!nonunit)++valid;
        if(!bad)++solved;
        cout<<"pair "<<bad<<" "<<nonunit<<" ";
        for(auto* w:{&a,&b}){
           for(int x:*w)cout<<(x<0?'-':'+');
           cout<<" ";
        }
        cout<<"\n";
    }
    template<bool store> void join(int m,U x){
        if(m){
            int j=__builtin_ctz(unsigned(m));m^=1<<j;
            for(auto& r:v[j].v)join<store>(m,x+r.mark*(j==1?2:1));
            return;
        }
        if(store){
            V id=V(keys.size()),p=bin(x,mask);
            prev.push_back(head[p]);head[p]=id;
            keys.push_back(x);
        }else{
            U k=goal-x;bool live=false;
            for(V id=head[bin(k,mask)];id!=UINT32_MAX;id=prev[id]){
                if(keys[id]!=k)continue;
                test(id,probed);live=true;
            }
            ++probed;matched+=live;
        }
    }
    void run(int id){
        string a,b;int x[9],y[9];
        check(bool(cin>>a>>b));
        for(auto s:{x,y})for(int j=0;j<9;j++)check(bool(cin>>s[j]));
        v[0].make(a,0,true,x);v[1].make(a,1,false,x);
        for(int j=0;j<3;j++)v[2+j].make(b,j,false,y);
        // A2 is the complemented reversal of A1, contributing
        // N_1(s)+111-2|D_1|=N_1(s)+sum A1 to every support count.
        int tgt=165-x[1]-x[4]-x[7];
        for(int j=0;j<12;j++)goal=goal*UINT64_C(104729)+tgt;
        U all=1,lo=0;parts=0;
        for(auto& l:v){
            U k=l.v.size();check(!k||all<=UINT64_MAX/k);all*=k;
        }
        if(all){
            for(int m=1;m<31;m++){
                U k=1;for(int j=0;j<5;j++)if(m>>j&1)k*=v[j].v.size();
                if(k>lo&&k<=all/k){lo=k;parts=m;}
            }
            check(lo>0&&lo<=32000000);
            V cap=1;while(cap<lo)cap*=2;
            mask=cap-1;head.assign(cap,UINT32_MAX);
            prev.reserve(lo);keys.reserve(lo);
            join<true>(parts,0);join<false>(31^parts,0);
            check(keys.size()==lo&&probed==all/lo);
        }
        cout<<"lift "<<id;
        for(auto& l:v)cout<<" "<<l.v.size();
        cout<<" "<<parts<<" "<<lo<<" "<<probed<<" "<<matched<<" "<<good<<" "<<valid<<" "<<solved<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int id;while(cin>>id){Verify t;t.run(id);}
}
