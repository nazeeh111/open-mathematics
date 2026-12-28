// A single word at length 333 whose triple sums are the second array.
// Work directly with the two differences of the minority positions within
// each orbit. Do not identify a pattern with its reflection or rotation.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Phase = array<int,111>;
using Form = array<int,36>;
using Matrix = vector<vector<int>>;
int red(int v){return (v%3+3)%3;}
int next_site(int i,int h,int d){return 37*((i/37+h)%3)+(i+d)%37;}
Phase add(Phase a,const Phase& b,int k=1){
    for(int i=0;i<111;i++)a[i]=red(a[i]+k*b[i]);
    return a;
}

vector<int> eliminate(Matrix& a,int n){
    vector<int> pivots;
    for(int j=0;j<n;j++){
        int p=int(pivots.size()),k=p;
        while(k<int(a.size())&&!a[k][j])++k;
        if(k==int(a.size()))continue;
        swap(a[p],a[k]);
        int u=a[p][j];
        for(int& z:a[p])z=z*u%3;
        for(int i=0;i<int(a.size());i++)if(i!=p&&a[i][j]){
            int v=a[i][j];
            for(int k=j;k<int(a[i].size());k++)a[i][k]=red(a[i][k]-v*a[p][k]);
        }
        pivots.push_back(j);
    }
    return pivots;
}

struct Problem{
    Phase R{};
    vector<Phase> offsets,steps,ker;
    vector<pair<int,int>> lags;

    void init(const string& code){
        assert(code.size()==111);
        for(int i=0;i<111;i++){
            int r=2*(code[i]-'0')-3;
            assert(abs(r)==1||abs(r)==3);
            R[37*(i%3)+i%37]=r;
        }
        int mixed=0;
        for(int t=0;t<3;t++){
            if(abs(R[37*t])==1)++mixed;
            for(int j=1;j<37;j++){
                int a=37*t+j,b=37*t+j*10%37,c=37*t+j*26%37;
                assert(R[a]==R[b]&&R[a]==R[c]);
                if(R[a]*R[a]!=1||a!=min({a,b,c}))continue;
                Phase u{},v{},w{};
                u[a]=u[b]=u[c]=v[b]=w[c]=1;
                offsets.push_back(u);steps.push_back(v);steps.push_back(w);
            }
        }
        assert(mixed==2&&offsets.size()==24&&steps.size()==48);
        for(int h=0;h<2;h++)for(int j=0,d=1;j<(h?12:6);j++,d=d*2%37)
            lags.push_back({h,d});
    }

    // Coefficients of the first and second powers of the phase difference.
    pair<Form,Form> moments(const Phase& a)const{
        Form L{},Q{};
        int k=0;
        for(auto [h,d]:lags){
            int x[3]{},y[3]{};
            for(int z=0;z<3;z++,d=d*10%37)for(int i=0;i<111;i++){
                int j=next_site(i,h,d);
                int v=a[j]-a[i]-(i/37+h>=3);
                int m=R[i]*R[j];
                x[z]+=m*v;
                y[z]+=m*v*v;
            }
            for(int z=1;z<3;z++){
                L[k]=red(x[z]-x[0]);Q[k]=red(y[z]-y[0]);k++;
            }
        }
        return {L,Q};
    }

    void linear(){
        assert((moments(Phase{})==pair<Form,Form>{}));
        for(auto a:offsets)assert((moments(a)==pair<Form,Form>{}));
        Matrix M(36,vector<int>(48));
        for(int j=0;j<48;j++){
            Form f=moments(steps[j]).first;
            for(int i=0;i<36;i++)M[i][j]=f[i];
        }
        auto pivots=eliminate(M,48);
        assert(pivots.size()==36);
        for(int i=0;i<48;i++){
            if(find(pivots.begin(),pivots.end(),i)!=pivots.end())continue;
            Phase v=steps[i];
            for(int j=0;j<36;j++)v=add(v,steps[pivots[j]],-M[j][i]);
            assert(moments(v).first==Form{});ker.push_back(v);
        }
        assert(ker.size()==12);
    }

    void solve()const{
        // For each nullspace basis vector and each offset, polarize Q.
        Form coeff[12][24]{};
        for(int l=0;l<12;l++){
            Form q=moments(ker[l]).second;
            for(int j=0;j<24;j++){
                Form f=moments(add(ker[l],offsets[j])).second;
                for(int k=0;k<36;k++)coeff[l][j][k]=red(f[k]-q[k]);
            }
        }
        int tried=0,possible=0;
        Matrix M(36,vector<int>(25));
        for(int mask=1;mask<531441;mask++){
            Phase v{};
            for(auto& row:M)fill(row.begin(),row.end(),0);
            for(int l=0,m=mask;m;l++,m/=3)if(int c=m%3){
                v=add(v,ker[l],c);
                for(int j=0;j<24;j++)for(int k=0;k<36;k++)M[k][j]+=c*coeff[l][j][k];
            }
            auto [linear,q]=moments(v);assert(linear==Form{});
            for(int k=0;k<36;k++){
                for(int j=0;j<24;j++)M[k][j]%=3;
                M[k][24]=red(-q[k]);
            }
            if(mask<30||mask%10007==0){
                Phase test=v;Form predicted=q;
                for(int j=0;j<24;j++){
                    int c=(mask*(j+5)+j*j)%3;
                    test=add(test,offsets[j],c);
                    for(int k=0;k<36;k++)predicted[k]=red(predicted[k]+c*M[k][j]);
                }
                assert(moments(test).second==predicted);
            }
            int rank=int(eliminate(M,24).size());
            bool ok=true;for(int j=rank;j<36;j++)if(M[j][24])ok=false;
            ++tried;possible+=ok;
        }
        cout<<"linear 36 48 12 systems "<<tried<<" consistent "<<possible<<endl;
        assert(tried==531440&&possible==0);
    }
};
int main(){
    string s;cin>>s;assert(cin);
    Problem z;z.init(s);z.linear();z.solve();
}
