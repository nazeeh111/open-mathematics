#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;

struct Gap {int start, end;};
using Gaps = vector<Gap>;

struct Scan {
    string word;
    vector<vector<int>> lcp;
    explicit Scan(string text):word(std::move(text)),lcp(word.size()+1,vector<int>(word.size()+1)) {
        int n=word.size();
        for(int i=n-1;i>=0;--i)
            for(int j=n-1;j>i;--j)
                if(word[i]==word[j])lcp[i][j]=1+lcp[i+1][j+1];
    }

    // The first uncovered position starts one of the remaining pieces.
    bool tiles(const Gaps& gaps,int remaining,int pairs) {
        if(gaps.empty()) return true;
        if(pairs==0 || gaps.size()>2*pairs) return false;
        int possible=0;
        for(size_t i=0;i<gaps.size();++i) {
            auto [start,end]=gaps[i];
            for(int a=start;a<end;++a) {
                for(size_t j=i;j<gaps.size();++j) {
                    auto [lo,hi]=gaps[j];
                    for(int b=max(a+1,lo);b<hi;++b)
                        possible=max(possible,min({lcp[a][b],end-a,hi-b,b-a}));
                }
            }
        }
        if(remaining>2*pairs*possible)return false;

        const int first=gaps.front().start;
        const int block_end=gaps.front().end;
        for(size_t j=0;j<gaps.size();++j) {
            auto [lo,hi]=gaps[j];
            for(int b=max(first+1,lo);b<hi;++b) {
                int upper=min({lcp[first][b],block_end-first,hi-b,b-first});
                for(int k=upper;k>=1;--k) {
                    Gaps rest;
                    if(j==0) {
                        if(first+k<b)rest.push_back({first+k,b});
                        if(b+k<hi)rest.push_back({b+k,hi});
                        rest.insert(rest.end(),gaps.begin()+1,gaps.end());
                    }else{
                        if(first+k<block_end)rest.push_back({first+k,block_end});
                        rest.insert(rest.end(),gaps.begin()+1,gaps.begin()+j);
                        if(lo<b)rest.push_back({lo,b});
                        if(b+k<hi)rest.push_back({b+k,hi});
                        rest.insert(rest.end(),gaps.begin()+j+1,gaps.end());
                    }
                    if(tiles(rest,remaining-2*k,pairs-1))return true;
                }
            }
        }
        return false;
    }

    string counterexample(int maximum) {
        int n=word.size();
        for(int i=0;i<n;++i) {
            int parity=0;
            for(int j=i+1;j<=min(n,i+maximum);++j) {
                parity^=(1<<(word[j-1]-'0'));
                if(parity==0 && tiles({{i,j}},j-i,5))
                    return word.substr(i,j-i);
            }
        }
        return {};
    }
};

int main(int argc,char**argv) {
    if(argc!=4)return 2;
    ifstream input(argv[1]);
    vector<string> words;
    string w;
    while(input>>w)words.push_back(w);
    int limit=stoi(argv[2]),length=stoi(argv[3]);
    if(words.size()<limit)return 2;
    for(int a=0;a<limit;++a) {
        for(int b=0;b<limit;++b)if(a!=b){
            string hit=Scan(words[a]+words[b]).counterexample(length);
            if(!hit.empty()){
                cout<<"hit "<<a<<" "<<b<<" "<<hit<<endl;
                return 1;
            }
        }
        cerr<<"checked first block "<<a+1<<" of "<<limit<<endl;
    }
    cout<<"No paired factor of length at most "<<length<<" across "<<limit<<" distinct blocks."<<endl;
}
