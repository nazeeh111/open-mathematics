// Independent census in two triples of columns. A code labels (u,v)
// with u=(A0-A2)/2 and v=(A1-A2)/2.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
struct Tile{int a,b,c,bar;};
vector<Tile> t;
int cosine[333];
struct Half{int w;array<int,3> rows;};
vector<Half> halves[19];
int signs[6][37][12];
int label(int a,int b){
    for(int i=0;i<(int)t.size();i++)if(t[i].a==a&&t[i].b==b)return i;
    return -1;
}
void init(){
    for(int&v:cosine)cin>>v;
    assert(cin&&cosine[0]==1000000&&cosine[111]==-500000);
    int best[7][7];for(auto&r:best)fill(r,r+7,9);
    for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
        int&v=best[(a-c)/2+3][(b-c)/2+3];
        v=min(v,(abs(a)==3)+(abs(b)==3)+(abs(c)==3));
    }
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(best[i][j]<9)t.push_back({i-3,j-3,best[i][j],0});
    assert(t.size()==37);
    for(auto&x:t){x.bar=label(x.b-x.a,x.b);assert(x.bar>=0);}
    for(int u=0;u<37;u++)for(int v=0;v<37;v++)for(int w=0;w<37;w++)
        halves[t[u].b+t[v].b+t[w].b+9].push_back({t[u].c+t[v].c+t[w].c,{u,v,w}});
    for(int j=0;j<6;j++)for(int v=0;v<37;v++)for(int h=0;h<12;h++){
        int u=t[v].a,w=t[v].b;
        int y=(1<<(h+j))%37;
        int val=0;
        // Use the real part after multiplication by omega squared.
        for(int a:{1,10,26}){
            int k=9*(a*y%37);
            val+=4*(u*(cosine[(222+k)%333]-cosine[(555-k)%333])
                   +w*(cosine[k]-cosine[(444-k)%333]));
        }
        signs[j][v][h]=val;
    }
}
void run(int d){
    long long total=0,least=0,pass=0;
    for(int a=0;a<19;a++){
        int b=18+d-a;if(b>18||b<0)continue;
        for(const auto&x:halves[a])for(const auto&y:halves[b]){
            if(x.w+y.w>9)continue;
            total++;
            array<int,12> v;
            copy(x.rows.begin(),x.rows.end(),v.begin());
            copy(y.rows.begin(),y.rows.end(),v.begin()+3);
            for(int i=0;i<6;i++)v[i+6]=t[v[i]].bar;
            if(*min_element(v.begin(),v.end())!=v[0])continue;
            bool ok=true;
            for(int i=1;i<12&&ok;i++)if(v[i]==v[0]){
                auto z=v;
                rotate(z.begin(),z.begin()+i,z.end());
                if(z<v)ok=false;
            }
            if(!ok)continue;
            least++;
            for(int h=0;h<12;h++){
                int z=-3000000;
                for(int i=0;i<6;i++)z+=signs[i][v[i]][h];
                if(abs(z)>44733500){ok=false;break;}
            }
            if(!ok)continue;
            cout<<d;
            for(int l=0;l<6;l++)cout<<" "<<v[l];
            cout<<"\n";pass++;
        }
    }
    cout<<"counts "<<d<<" "<<total<<" "<<least<<" "<<pass<<"\n";
}
int main(){ios::sync_with_stdio(false);init();run(1);run(2);}
