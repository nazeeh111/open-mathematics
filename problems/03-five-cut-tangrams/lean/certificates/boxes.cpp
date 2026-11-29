// Generate rectangular certificates for the parity-selected factor ranges.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

struct Point {int start, end;};
struct Bounds {int lo, start, stop, hi;};
struct JumpIndex {
    int left[512][12], right[512][12];
    explicit JumpIndex(const string& text) {
        int lcp[513][513]={};
        for(int p=511;p>=0;--p) for(int q=511;q>p;--q) {
            if(text[p]==text[q]) lcp[p][q]=1+lcp[p+1][q+1];
        }
        for(int p=0;p<512;++p) for(int k=1;k<=11;++k) {
            left[p][k]=-1; right[p][k]=513;
            for(int q=0;q+k<=p;++q) if(lcp[q][p]>=k) left[p][k]=q;
            for(int q=p+k;q<512;++q) if(lcp[p][q]>=k){right[p][k]=q;break;}
        }
    }
    int longest(const Bounds& box,int p) const {
        int k=1;
        while(k<=11 && p+k<=box.hi &&
              (left[p][k]>=box.lo || right[p][k]+k<=box.hi)) ++k;
        return k-1;
    }
    bool excludes(const Bounds& box,int cursor,int steps) const {
        while(cursor<box.stop && steps-->0) {
            int jump=longest(box,cursor);
            if(jump==0)return true;
            cursor+=jump;
        }
        return cursor<box.stop;
    }
    uint64_t hints(const Bounds& box) const {
        uint64_t trace=0;
        int cursor=box.start;
        for(int step=0;step<10;++step) {
            int jump=longest(box,cursor);
            if(jump==0) break;
            // Width 12 cannot repeat in an actual short factor. Spend any
            // available slack on free jumps before using a dictionary query.
            if(excludes(box,cursor+11,9-step))jump=11;
            trace|=uint64_t(jump)<<(4*step);
            cursor+=jump;
        }
        return trace;
    }
};
struct Generator {
    const JumpIndex& index;
    ofstream out;
    int leaves=0, exceptional=0;
    Generator(const JumpIndex& ix,const string& path):index(ix),out(path) {
        if(!out)throw runtime_error("cannot write certificate");
    }
    void tree(vector<Point> points) {
        if(points.empty())throw runtime_error("empty branch");
        Bounds box{512,0,512,0};
        for(Point p:points) {
            box.lo=min(box.lo,p.start);box.start=max(box.start,p.start);
            box.stop=min(box.stop,p.end);box.hi=max(box.hi,p.end);
        }
        if(index.excludes(box,box.start,10)){
            ++leaves;
            out<<"B "<<box.lo<<' '<<box.start<<' '<<box.stop<<' '<<box.hi<<' '<<index.hints(box)<<'\n';
            return;
        }
        if(points.size()==1){
            ++exceptional;
            out<<"R "<<points[0].start<<' '<<points[0].end-points[0].start<<'\n';
            return;
        }
        bool byStart=box.start-box.lo>=box.hi-box.stop;
        auto key=[=](Point p){return byStart?p.start:p.end;};
        sort(points.begin(),points.end(),[&](Point l,Point r){return key(l)<key(r);});
        int split=key(points[points.size()/2]);
        if(split==key(points.front()))split++;
        auto mid=partition_point(points.begin(),points.end(),[&](Point p){return key(p)<split;});
        if(mid==points.end()||mid==points.begin())throw runtime_error("invalid split");
        out<<(byStart?"S ":"E ")<<split<<'\n';
        tree(vector<Point>(points.begin(),mid));
        tree(vector<Point>(mid,points.end()));
    }
};

int main(int argc,char** argv) {
    if(argc!=3){cerr<<"usage: boxes source17.txt output-directory\n";return 2;}
    ifstream in(argv[1]);vector<string> words;string w;
    while(in>>w)words.push_back(w);
    if(words.size()!=17)return 2;
    for(const string& s:words) if(s.size()!=256 || s.find_first_not_of("01234")!=string::npos)return 2;
    long leaves=0,residuals=0,cases=0;
    for(int a=0;a<17;++a) for(int b=0;b<17;++b) if(a!=b){
        string text=words[a]+words[b];
        JumpIndex ix(text);
        int parity[513]={};
        for(int i=0;i<512;++i)parity[i+1]=parity[i]^(1<<(text[i]-'0'));
        for(int interior=0;interior<=int(b==(a+1)%17);++interior){
            vector<Point> points;
            for(int s=0;s<256;++s)for(int n=1;n<=180;++n)
                if((s+n<=256)==interior && parity[s]==parity[s+n]) points.push_back({s,s+n});
            string filename=string(argv[2])+"/"+to_string(a)+"_"+to_string(b)+(interior?"_i":"_s")+".txt";
            Generator gen(ix,filename);
            gen.tree(points);leaves+=gen.leaves;residuals+=gen.exceptional;cases+=points.size();
        }
    }
    cout<<cases<<" range cases, "<<leaves<<" rectangles, "<<residuals<<" residual occurrences\n";
}
