// Write one explicit ternary word for every input graph. The reader does
// not depend on this depth-first search or the original generation program.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using M=uint64_t;
M bit(int i){return M(1)<<i;}
int low(M x){return __builtin_ctzll(x);}
int sizeOf(M x){return __builtin_popcountll(x);}
struct Partition {
    M incident[23]{},cycles[23]{};
    int first[46]{},delta[46]{},length=0,n=0;
    explicit Partition(const string& key) {
        n=key.at(0)-63;
        if(n<16 || n>23 || int(key.size())!=1+(n*(n-1)+11)/12)throw runtime_error("order");
        int q=0,t=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++,t++)
            if((key[t/6+1]-63)&(32>>(t%6))) {
                if(q>=46)throw runtime_error("size");
                first[q]=j;delta[q]=i^j;
                incident[i]|=bit(q);incident[j]|=bit(q);++q;
            }
        for(int i=0;i<n;i++)if(sizeOf(incident[i])!=4)throw runtime_error("degree");
    }
    bool seek(M unused,int count=0) {
        if(!unused) {length=count;return true;}
        M chosen=unused;
        for(M s:incident)if(sizeOf(s&unused)==2){chosen=s&unused;break;}
        int e=low(chosen);
        return path(unused,count,first[e],first[e]^delta[e],bit(first[e]),bit(e));
    }
    bool path(M unused,int count,int begin,int v,M seen,M used) {
        if(begin==v) {
            if(sizeOf(used)%2)return false;
            cycles[count]=used;
            return seek(unused^used,count+1);
        }
        if(seen&bit(v))return false;
        for(M t=(unused^used)&incident[v];t;t&=t-1)
            if(path(unused,count,begin,v^delta[low(t)],seen|bit(v),used|(t&-t)))return true;
        return false;
    }
    M encode()const {
        M code=0;
        for(int i=n-1;i>=0;--i) {
            M a=incident[i],b=a&-a;
            int j=0;
            while(j<length && !(cycles[j]&b))++j;
            if(j==length)throw runtime_error("missing visit");
            M partner=(a^b)&cycles[j];
            if(sizeOf(partner)!=1)throw runtime_error("invalid visit");
            code=code*3+sizeOf(a&(partner-1))-1;
        }
        return code;
    }
};
int main(){
    string s;
    while(getline(cin,s)) {
        Partition p(s);
        if(!p.seek(bit(2*p.n)-1)){cerr<<"unresolved "<<s<<endl;return 1;}
        cout<<s<<' '<<p.encode()<<'\n';
    }
    return !cin.eof() || !cout;
}
