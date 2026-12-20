// Degree-four multiplication on the rank-six core.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

using Point = array<int,5>;
using Vec = array<int,6>;
set<Point> seen;
map<int,int> ranks;
vector<int> domain, target;
int var[6] = {1,5,25,125,625,3125};
int tested=0;

int dimension(const Point& ps) {
    // Three relations with columns e1,e1,e2,e2 and five affine points.
    // Eliminate the first and third positions and the affine origin.
    Vec x={1,0,0,0,0,0}, y={0,1,0,0,0,0}, z={0,0,1,1,1,1};
    for(int i=0;i<4;i++){ x[i+2]=ps[i+1]%5; y[i+2]=ps[i+1]/5; }
    vector<int> terms(15625);
    for(int i=0;i<6;i++) for(int j=0;j<6;j++) for(int k=0;k<6;k++)
        terms[var[i]+var[j]+var[k]]+=x[i]*y[j]*z[k];
    vector<array<int,120>> rows(target.size());
    for(int i=0;i<int(target.size());i++) for(int j=0;j<120;j++){
        int u=target[i], m=domain[j];
        bool ok=true;
        for(int p:var) if((m/p)%5>(u/p)%5) ok=false;
        if(ok) rows[i][j]=terms[u-m]%5;
    }
    int r=0;
    for(int j=0;j<120;j++){
        int i=r;
        while(i<int(rows.size()) && !rows[i][j]) i++;
        if(i==int(rows.size())) continue;
        swap(rows[i],rows[r]);
        for(i=r+1;i<int(rows.size());i++){
            int u=rows[i][j];
            if(!u) continue;
            for(int k=j;k<120;k++)
                rows[i][k]=(rows[i][k]*rows[r][j]+(5-u)*rows[r][k])%5;
        }
        r++;
    }
    return r;
}

void sample(Point p){
    for(int a=0;a<5;a++) for(int b=0;b<5;b++) if(a+b) {
        int counts[5]={};
        for(int v:p) counts[(a*(v%5)+b*(v/5))%5]++;
        if(*max_element(counts,counts+5) > (a*b==0?2:4)) return;
    }
    tested++;
    Point best=p;
    for(int t:p) for(int j=1;j<=4;j++) for(int k=1;k<=4;k++) for(int s=0;s<=1;s++){
        Point q=p;
        for(auto &v:q){
            int a=((v%5)+5-t%5)*j%5,b=((v/5)+5-t/5)*k%5;
            v=s?5*a+b:a+5*b;
        }
        sort(q.begin(),q.end()); best=min(q,best);
    }
    if(!seen.insert(best).second) return;
    int r=dimension(best);
    ranks[r]++;
    if(r!=117) {
        cout<<"unexpected "<<r<<" at"; for(auto v:best)cout<<" "<<v;
        cout<<endl;
    }
}

void recur(Point p,int i){
    if(i==5){sample(p);return;}
    for(int a=p[i-1];a<25;a++){p[i]=a;recur(p,i+1);}
}
int main(){
    for(int i=0;i<15625;i++){
        int t=0; bool ok=true;
        for(int p:var){t+=i/p%5; if(i/p%5==4)ok=false;}
        if(ok && t==4) domain.push_back(i);
        if(ok && t==7) target.push_back(i);
    }
    if(domain.size()!=120 || target.size()!=456) throw logic_error("basis");
    recur(Point{},1);
    cout<<"normalized "<<tested<<" representatives "<<seen.size()<<endl;
    for(auto p:ranks)cout<<"rank "<<p.first<<" count "<<p.second<<endl;
    if(tested!=8992 || seen.size()!=74 || ranks[117]!=74)
        throw logic_error("rank-six core");
}
