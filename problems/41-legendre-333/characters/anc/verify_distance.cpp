// Verify lower bounds on Hamming distance from two given sign words.
// Derive the correlations at every lag and the site scores directly.
// Only the encoding of a weight list uses the supplied multiplier.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int n=333;
using C=array<int,4>;
void require(bool b){
    if(!b){cerr<<"rejected Hamming-distance certificate"<<endl;exit(4);}
}
int read(){
    int a;require(bool(cin>>a));return a;
}
struct Checker{
    int s[2][2*n],orbit[n]{},sgn[n]{},w[n]{};
    vector<int> ids[4];
    int val[n*2],goal,bound;
    int64_t nodes=0;
    void init(const string& a,const string& b,int h){
        require(a.size()==n&&b.size()==n&&(h==121||h==232));
        for(int t=0;t<2;t++){
            auto& line=t?b:a;
            int sum=0;
            for(int i=0;i<n;i++){
                require(line[i]=='-'||line[i]=='+');
                int x=line[i]=='-'?-1:1;
                sum+=x;
                s[t][i]=s[t][i+n]=x;
                ids[2*t+(x<0)].push_back(t*n+i);
            }
            require(sum==1);
        }
        int size=0;
        bool failed=false;
        for(int d=1;d<=n/2;d++){
            if(!orbit[d]){
                ++size;
                for(int u=d,j=0;j<3;j++,u=u*h%n){
                    require(orbit[u]==0||orbit[u]==size);
                    orbit[u]=orbit[n-u]=size;
                }
            }
            int v=2;
            for(int k=0;k<2;k++)for(int i=0;i<n;i++)v+=s[k][i]*s[k][i+d];
            require(v%12==0);
            sgn[d]=sgn[n-d]=(v>0)-(v<0);
            if(v)failed=true;
        }
        require(size==56&&failed);
    }
    void weights(int kind){
        require(0<=kind&&kind<=2);
        int coeff[57]{};
        if(kind)for(int j=1;j<=56;j++){
            int a=read();
            require(-768<=a&&a<=768);
            coeff[j]=a;
        }
        int z=0;
        bound=0;
        for(int d=0;d<n;d++){
            w[d]=kind?coeff[orbit[d]]:768*sgn[d];
            z+=2*w[d];bound=max(bound,abs(w[d]));
        }
        // The target has off-diagonal value -2. w[0] is zero.
        require(w[0]==0&&bound>0);
        for(int r=0;r<2;r++)for(int i=0;i<n;i++){
            int v=0;
            for(int j=0;j<n;j++)v+=w[j]*s[r][i+j];
            val[r*n+i]=v*s[r][i];
            z+=val[r*n+i];
        }
        require(z%4==0);
        goal=z/4;
    }
    bool joint(int r)const{
        int best[4][9]{};
        for(int c=0;c<4;c++){
            vector<int> v;
            for(int i:ids[c])v.push_back(val[i]);
            nth_element(v.begin(),v.begin()+r,v.end(),greater<int>());
            sort(v.begin(),v.begin()+r,greater<int>());
            for(int j=1;j<=r;j++)best[c][j]=best[c][j-1]+v[j-1];
        }
        for(int i=0;i<=r;i++)for(int j=0;i+j<=r;j++){
            int sum=best[0][i]+best[1][i]+best[2][j]+best[3][j];
            if(sum+bound*(2*i*(2*i-1)+2*j*(2*j-1))>=goal)return false;
        }
        return true;
    }
    // Split into include and exclude branches. Stack frames use four
    // small lists of largest values, with scores updated in place.
    bool exclude(C need,int target,bool leaf){
        ++nodes;
        int top=0,t=-1,big=-1,chosen=-1;
        for(int c=3;c>=0;c--){
            int k=need[c];if(!k)continue;
            if(int(ids[c].size())<k)return true;
            int high[8],m=0;
            for(int i:ids[c]){
                if(m>=k&&val[high[k-1]]>=val[i])continue;
                int j=min(m,k-1);
                while(j>0&&val[high[j-1]]<val[i]){high[j]=high[j-1];j--;}
                high[j]=i;
                if(m<k)m++;
            }
            for(int j=0;j<k;j++)top+=val[high[j]];
            if(k>big){big=k;t=c;chosen=high[0];}
        }
        for(int k:{need[0]+need[1],need[2]+need[3]})top+=bound*k*(k-1);
        if(top<target)return true;
        if(t<0||!leaf)return false;
        auto& v=ids[t];
        auto pos=find(v.begin(),v.end(),chosen);
        require(pos!=v.end());
        v.erase(pos);
        int row=t/2;
        auto adjust=[&](int d){
            int x=s[row][chosen%n];
            for(int j=2*row;j<=2*row+1;j++)for(int i:ids[j]){
                val[i]+=d*x*w[abs(i-chosen)]*s[row][i%n];
            }
        };
        adjust(-2);need[t]--;
        bool a=exclude(need,target-val[chosen],true);
        adjust(2);need[t]++;
        bool b=a&&exclude(need,target,true);
        v.push_back(chosen);
        return b;
    }
    void proof(int k){
        require(k>=0&&k<=16&&k%2==0);
        if(k){
            int kind=read();require(kind==0||kind==1);
            weights(kind);require(joint(k/2));
        }
        for(int r=k/2+1;r<=8;r++)for(int a=0;a<=r;a++){
            int kind=read();
            weights(kind);
            C need={a,a,r-a,r-a};
            require(exclude(need,goal,kind==2));
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int z,t;
    int64_t nodes=0;
    while(cin>>z>>t){
        int h=read();
        string a,b;
        require(bool(cin>>a>>b));
        Checker v{};
        v.init(a,b,h);
        v.proof(read());
        cout<<z<<" "<<t<<" "<<v.nodes<<"\n";
        nodes+=v.nodes;
    }
    require(cin.eof());
    cerr<<"verified "<<nodes<<endl;
}
