// Exact finite-state test for C=pW, D=qW over F_5.
// Input lines have label, p, q in increasing degree, both constant terms one.
// Reads lengths 6..254. The production computation uses 170.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
#include <array>
#include <stdexcept>
#include <queue>
using namespace std;
using U=uint64_t;
constexpr int N=260;
inline int rem(int x){return (x+2502)%5-2;}
struct Step{
    int next;
    unsigned char out;
};
struct Machine{
    int n,S,r,first;
    string name,p,q;
    vector<array<Step,4>> go;
    vector<array<int,3>> back,back1;
    vector<vector<unsigned char>> dist;
    int maximum=0;
    Machine(string label,string a,string b,int n):n(n),name(label),p(a),q(b){
        S=1;
        r=p.size()-1;
        if(q.size()!=p.size()||!r||r>8||p.front()!='1'||q.front()!='1'||p.back()=='0'||q.back()=='0')
            throw invalid_argument("polynomial");
        first=r+1;
        for(int i=0;i<=r;i++){
            if(i)S*=5;
            if(p[i]!=q[i])first=min(first,i);
            if((p[i]-'0')*(q[r]-'0')%5!=q[r-i]-'0'||(q[i]-'0')*(p[r]-'0')%5!=p[r-i]-'0')throw invalid_argument("reciprocal");
        }
        go.resize(S);back.resize(S);back1.resize(S);
        for(int i=0;i<S;i++){back[i].fill(-1);back1[i].fill(-1);}
        auto insert=[](array<int,3>&dest,int x){
            for(int&y:dest)if(y==-1){y=x;return;}
            throw invalid_argument("degree");
        };
        // A state encodes the previous r coefficients of W, newest first.
        // For each C coefficient the new W coefficient, hence D, is forced.
        for(int i=0;i<S;i++){
            int z=i,v=0,w=0;
            for(int j=1;j<=r;j++,z/=5){
                v+=(p[j]-'0')*(z%5);
                w+=(q[j]-'0')*(z%5);
            }
            auto& g=go[i];for(auto& t:g)t={-1,0};
            for(int c=-1;c<=1;c++){
                int d=rem(c+w-v);
                if(abs(d)>1)continue;
                int u=(c-v+1000)%5;
                int k=(5*i)%S+u;
                int col=c==0?0:c==1?1:2;
                g[col]={k,(unsigned char)(d!=0)};
                insert(back[k],i);
                if(d)insert(back1[k],i);
            }
            if(g[1].next==-1&&g[2].next!=-1){g[1]=g[2];g[2].next=-1;}
            if(!i)g[2].next=-1; // independent sign of each excursion
        }
        // Existence of an arbitrary prefix followed by exactly t nonzero D's.
        vector<int> curr{0},next;
        vector<unsigned char> seen(S);
        int max_t=S<5000?n/2:((S>80000)?15:35);
        for(int t=0;t<=max_t;++t){
            dist.emplace_back(S,255);
            auto &row=dist.back();
            vector<int> visit=curr;
            for(int j:visit)row[j]=0;
            for(size_t l=0;l<visit.size();l++){
                int i=visit[l];
                if(row[i]>=min(n,254))continue;
                for(int k:back[i])if(k>=0&&row[k]==255){
                    row[k]=row[i]+1;
                    visit.push_back(k);
                }
            }
            next.clear();fill(seen.begin(),seen.end(),0);
            for(int k:curr)for(int j:back1[k])if(j>=0&&!seen[j]){
                seen[j]=1;next.push_back(j);
            }
            curr.swap(next);
            maximum=t;
        }
    }
};
struct Search{
    int n,L,h,s;
    unsigned char C[N],D[N];
    int state[N]{};
    const unsigned char* dst[N];
    int bound[N];
    U count=0,work=0,found=0;
    const Machine &m;
    const array<Step,4>*go;
    Search(const Machine& machine):m(machine),go(m.go.data()){}
    void run(int i) {
        ++work;
        if(i==L){
            found++;
            cout<<"hit "<<m.name<<' '<<h<<' '<<s<<' ';
            for(int j=0;j<L;j++)cout<<!!C[j];
            for(int j=L;j<n;j++)cout<<'0';
            cout<<'\n';
            return;
        }
        // The current C support bit follows from the earlier D bit.
        // The mirror and the final s nonzero D coefficients give extra checks.
        bool in=i<s||!D[i-s];
        if(2*i>=L&&in!=bool(D[L-1-i]))return;
        int k=i%h;
        int old=state[k];
        C[i]=in;
        const Step *st=go[old].data();
        for(int j=in;j<=(in?2:0);j++){
            int b=st[j].out,u=st[j].next;
            if(u<0)break;
            if(i+s>=L&&!b)continue;
            if(i*2>=L-1&&b!=(2*i==L-1?in:C[L-1-i]))continue;
            if(dst[i][u]>bound[i])continue;
            D[i]=b;state[k]=u;
            run(i+1);
        }
        state[k]=old;
    }
    void process(){
        n=m.n;
        for(h=1;m.r*h<n-1;h++){
            for(s=1;s<n/2&&s+m.r*h<n;s++){
                if(s+m.first*h>=n/2)continue; // tested by first-half blocks
                L=n-s;
                if(min(h,s)>L-m.r*h)continue;
                for(int i=0;i<L;++i){
                    // Future length in this residue, and the number at the
                    // end whose D coefficients must be nonzero. Replacing t
                    // by zero merely drops that test for the distance table.
                    int r=(L-1-i)/h;
                    int t=r-max(0,(L-s-1-i)/h);
                    if(t>m.maximum)t=0;
                    dst[i]=m.dist[t].data();
                    bound[i]=r-t;
                }
                work=0;
                run(0);
                count+=work;
            }
        }
    }
};
int main(int argc,char **argv) {
    if(argc!=2)return 2;
    int n=stoi(argv[1]);
    if(n<6||n>254||n%2)return 2;
    string name,p,q;
    while(cin>>name>>p>>q) {
        Machine m(name,p,q,n);
        Search s(m);
        s.process();
        cout<<"done "<<name<<" "<<s.count<<" "<<s.found<<endl;
    }
}
