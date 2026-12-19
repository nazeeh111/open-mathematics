// C++17. Exhaust all meshes of the 12-point fixture by oriented frontier.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

#ifdef NDEBUG
#error Build with assertions
#endif
using namespace std;

constexpr int n = 12, F = 220, M = 495;
using Vec = array<int64_t,3>;
using Cell = array<int,4>;
using Tri = array<int,3>;
using Bits = bitset<M>;
using Key = vector<uint16_t>;
Vec x[n];
Tri face[F];
Cell cell[M], facet[M], signof[M];
bool deep[M];
Bits possible[F][2], separate[M];
int demand[F];  // -1 closed, 0 unseen, 1 or 2 prescribed side
vector<int> open_faces, stack_ids;
vector<Key> keys;
map<int,int> hist;
int pulls;

Vec sub(Vec a, Vec b) {
    return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};
}
Vec cross(Vec a, Vec b) {
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
int64_t dot(Vec a, Vec b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}
int64_t orient(Tri f, int d) {
    auto [a,b,c]=f;
    return dot(cross(sub(x[b],x[a]),sub(x[c],x[a])),sub(x[d],x[a]));
}

bool disjoint_interiors(Cell A, Cell B) {
    // Any success is an explicit separating plane. All face normals and
    // all pairs of edge directions are tested (separating-axis theorem).
    auto separates = [&](Vec u) {
        if (u == Vec{}) return false;
        int64_t l=dot(u,x[A[0]]), r=l, s=dot(u,x[B[0]]), t=s;
        for (int i=1;i<4;i++) {
            int64_t a=dot(u,x[A[i]]), b=dot(u,x[B[i]]);
            l=min(l,a); r=max(r,a); s=min(s,b); t=max(t,b);
        }
        return r<=s || t<=l;
    };
    for (auto T:{A,B}) for(int i=0;i<4;i++) {
        Vec o=x[T[i]];
        if (separates(cross(sub(x[T[(i+1)%4]],o),sub(x[T[(i+2)%4]],o)))) return true;
    }
    for(int i=0;i<4;i++) for(int j=0;j<i;j++)
        for(int a=0;a<4;a++) for(int b=0;b<a;b++)
            if(separates(cross(sub(x[A[i]],x[A[j]]),sub(x[B[a]],x[B[b]])))) return true;
    return false;
}

void record() {
    Key k;
    for (int i:stack_ids) if (deep[i]) k.push_back(i);
    ++hist[int(k.size())];
    if (k.empty()) {
        int count=0;
        for (int p=0;p<n;p++) {
            bool common=true;
            for (int i:stack_ids) common &= binary_search(cell[i].begin(),cell[i].end(),p);
            count+=common;
        }
        assert(count==1); ++pulls;
    } else {
        sort(k.begin(),k.end());
        keys.push_back(std::move(k));
    }
}

void search(const Bits& allowed) {
    int best=M+1;
    Bits choices;
    for (int f:open_faces) if (demand[f]>0) {
        Bits next=allowed & possible[f][demand[f]-1];
        int c=int(next.count());
        if (!c) return;
        if (c<best) { best=c; choices=next; }
    }
    if (best>M) { record(); return; }
    for (int i=0;i<M;i++) if (choices[i]) {
        Cell prev{};
        bool ok=true;
        for(int j=0;j<4;j++) {
            prev[j]=demand[facet[i][j]];
            if (prev[j] && prev[j]!=signof[i][j]) ok=false;
        }
        if(!ok) continue;
        size_t sz=open_faces.size();
        for(int j=0;j<4;j++) {
            int f=facet[i][j];
            if (!prev[j]) open_faces.push_back(f);
            demand[f]=prev[j] ? -1 : 3-signof[i][j];
        }
        stack_ids.push_back(i);
        search(allowed & separate[i]);
        stack_ids.pop_back();
        open_faces.resize(sz);
        for(int j=0;j<4;j++) demand[facet[i][j]]=prev[j];
    }
}

int main() {
    for(auto& p:x) for(auto& w:p) {
        if(!(cin>>w)) return 1;
        assert(-10000<=w && w<=10000);
    }
    int f=0, t=0;
    map<Tri,int> id;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++)
        for(int c=b+1;c<n;c++) {
            face[f]={a,b,c}; id[face[f]]=f;
            for(int d=c+1;d<n;d++) cell[t++]={a,b,c,d};
            f++;
        }
    assert(f==F && t==M);
    for(int i=0;i<M;i++) {
        for(int j=0;j<4;j++) {
            Tri tri{};
            for(int a=0,h=0;a<4;a++) if (a!=j) tri[h++]=cell[i][a];
            int k=facet[i][j]=id.at(tri);
            auto z=orient(tri,cell[i][j]);
            assert(z);
            int a=signof[i][j]=1+(z>0);
            possible[k][a-1].set(i);
        }
        for (int j=0;j<i;j++) if (disjoint_interiors(cell[i],cell[j])) {
            separate[i].set(j); separate[j].set(i);
        }
    }
    for(int i=0;i<F;i++) for(int j=0;j<2;j++) if (possible[i][j].none()) {
        demand[i]=2-j;
        open_faces.push_back(i);
    }
    assert(open_faces.size()==20);
    for(int i=0;i<M;i++) {
        deep[i]=true;
        for(int j:facet[i]) if (demand[j]) deep[i]=false;
    }
    Bits all; all.set();
    search(all);
    sort(keys.begin(), keys.end());
    assert(adjacent_find(keys.begin(),keys.end())==keys.end());
    for(auto [i,c]:hist) cout<<i<<" "<<c<<"\n";
    cout<<"all "<<keys.size()+pulls<<", pulls "<<pulls<<", distinct nonempty sets "<<keys.size()<<"\n";
}
