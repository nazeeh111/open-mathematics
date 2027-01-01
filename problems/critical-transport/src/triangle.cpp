// A growing cut in an equilateral triangular patch of the dual tiling.
// The left insertion adds a distinguished end. Reading out a pair or
// one through end gives all bottom-bottom and left-bottom entries.
#include "basis.hpp"
static vector<double> step(const Basis& B,const vector<double>& in,double n,bool inject){
    const size_t N=B.word.size(),start=inject?N-in.size():0;
    const double x=1/sqrt(2+sqrt(2-n)),x2=x*x;
    vector<double> v(N),buf(N);
    for(size_t j=0;j<in.size();j++){
        assert(symbol(B.word[start+j],0)==(inject?3:0));
        v[start+j]=in[j];
    }
    for(int p=0;p<B.m-1;p++){
        fill(buf.begin(),buf.end(),0.);
        const auto &to=B.jump[p];
        for(size_t j=0;j<N;j++)if(v[j]){
            int deg=!!symbol(B.word[j],p)+!!symbol(B.word[j],p+1);
            buf[j]+=v[j]*(deg==0?1:deg==1?x:x2);
            uint32_t i=to[j];
            buf[i&Basis::mask]+=v[j]*((i&Basis::cycle)?x2*n:x2);
        }
        v.swap(buf);
    }
    for(size_t j=0;j<N;j++)if(symbol(B.word[j],B.m-1))v[j]*=x;
    return v;
}
int main(int argc,char** argv){
    int M=argc>1?atoi(argv[1]):12;
    vector<double> ns;
    for(int i=2;i<argc;i++)ns.push_back(atof(argv[i]));
    cout<<"m,n,s,t,base,left,vacuum\n"<<setprecision(17);
    vector<vector<double>> vacuum(ns.size(),vector<double>(1,1.));
    vector<vector<vector<double>>> left(ns.size());
    for(int m=1;m<=M;m++){
        Basis closed(m,false), chord(m,true);
        vector<vector<size_t>> pair_index(m,vector<size_t>(m));
        int seen=0;
        for(size_t j=1;j<closed.word.size();j++){
            Key w=closed.word[j];
            if(__builtin_popcountll(w)==2){
                int a=__builtin_ctzll(w)/2,b=(63-__builtin_clzll(w))/2;
                pair_index[a][b]=pair_index[b][a]=j;
                seen++;
            }
        }
        assert(seen==m*(m-1)/2);
        for(size_t k=0;k<ns.size();k++){
            const double n=ns[k];
            if(n && m>14) {left[k].clear();vacuum[k].clear();continue;}
            for(auto& v:left[k]) v=step(chord,v,n,false);
            left[k].push_back(step(chord,vacuum[k],n,true));
            vacuum[k]=step(closed,vacuum[k],n,false);
            const double z=vacuum[k][0];
            for(int s=0;s<m;s++)for(int t=0;t<m;t++){
                double b=(s==t)?0.:vacuum[k][pair_index[s][t]]/z;
                double l=left[k][m-1-t][chord.singleton[s]]/z;
                cout<<m<<","<<n<<","<<s<<","<<t<<","<<b<<","<<l<<","<<z<<"\n";
            }
        }
        cout.flush();
    }
}
