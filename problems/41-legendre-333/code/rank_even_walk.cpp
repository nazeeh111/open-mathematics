#include "rank_even.hpp"
struct Move{int index[18],letter[18][49];};
vector<Move> moves;
static int image(int a,int b,int j,int k){
    int t[3]{};t[j%3]+=a;t[k%3]+=b;
    return code(t[0]-t[2],t[1]-t[2]);
}
static void symmetry(int tag,D c){
    moves.clear();
    for(int k=0;k<18;k+=(tag?1:2))for(int l=0;l<9;l++){
       int h=(1<<k)%9;Move op{};bool ok=true;
       for(int t=0;t<3;t++){
          int u=(t*h+l)%9,v=((t+3)*h+l)%9,r=u%3;
          if(image(c[2*t],c[2*t+1],u/3,v/3)!=code(c[2*r],c[2*r+1]))ok=false;
          for(int i=0;i<6;i++){
             int f=i+k,j=6*r+f%6,g=tag?0:f/6;
             op.index[j]=6*t+i;
             for(int a=0;a<49;a++)op.letter[j][a]=image(a/7-3,a%7-3,u/3+g,v/3+g);
          }
       }
       if(ok)moves.push_back(op);
    }
}
static bool canonical(const int* v){
   for(auto& op:moves)for(int i=0;i<18;i++){
      int z=op.letter[i][v[op.index[i]]];
      if(z<v[i])return false;
      if(z>v[i])break;
   }
   return true;
}
struct Walk{
    int tag,cap;
    D center{};
    V basis[36],shift;
    I h[36],mu[36][36]{},alpha[36],nodes=0,leaves=0,inside=0,legal=0,small=0,tight=0,kept=0;
    int coeff[36]{};
    void vector_test(){
        ++leaves;
        V v=shift;
        for(int i=0;i<36;i++)if(coeff[i]){
            for(int j=0;j<36;j++)v[j]+=coeff[i]*basis[i][j];
        }
        int q=0,a[18],sign=3;
        for(int i=0;i<18;i++){
            int x=v[i],y=v[i+18];
            need(abs(x)<=20000&&abs(y)<=20000);
            int t=norm(x,y);
            if(t>cap-q)return;
            q+=t;
            a[i]=code(x,y);
            if(abs(x)>3||abs(y)>3||abs(x-y)>3)sign=0;
        }
        ++inside;
        if(!sign)return;
        ++legal;
        for(int i=0;i<6;i++){
           int id=(a[i]*49+a[i+6])*49+a[i+12];
           int m=possible[id]+2*possible[49*49*49-1-id];
           if(i%2)m=(m>>1)|((m&1)<<1);
           sign&=m;if(!sign)return;
        }
        ++small;
        if(tag&&!short9(center,v.data()))return;
        ++tight;
        if(!canonical(a))return;
        ++kept;
        cout<<q<<" "<<sign<<" ";for(int z:a)cout<<char('A'+z);cout<<"\n";
    }
    void visit(int j,I budget,I err){
        if(j<0){vector_test();return;}
        ++nodes;
        I z=alpha[j];
        for(int k=j+1;k<36;k++)z+=coeff[k]*mu[k][j];
        need(abs(z)<(I(1)<<35));
        int m=first(z);
        for(int sign:{1,-1}){
            int x=sign==1?m:m-1;
            for(;;x+=sign){
                I r=max(I(0),abs(z+I(S)*x)-err);
                if(r>20*S)break;
                I charge=(r*r*h[j])>>32;
                if(charge>budget)break;
                need(abs(x)<10000);
                coeff[j]=x;
                visit(j-1,budget-charge,err+abs(x));
            }
        }
    }
    void run(){
        need(bool(cin>>tag>>cap)&&tag>=0&&tag<=4&&cap<=45);
        for(int& t:center)need(bool(cin>>t));
        for(int i=0;i<36;i++){
            for(auto& x:basis[i])need(bool(cin>>x)&&abs(x)<=20);
            need(bool(cin>>h[i])&&h[i]>S&&h[i]<=64*S);
            for(int j=0;j<i;j++)need(bool(cin>>mu[i][j])&&abs(mu[i][j])<=S);
        }
        for(int& x:shift)need(bool(cin>>x));
        for(I& x:alpha)need(bool(cin>>x)&&abs(x)<=100*S);
        columns();if(tag)nine();
        symmetry(tag,center);
        need(!moves.empty());
        visit(35,2*cap*S,1);
        cout<<"done "<<tag<<" "<<cap<<" "<<moves.size()<<" "<<nodes<<" "<<leaves<<" "<<inside<<" "<<legal
            <<" "<<small<<" "<<tight<<" "<<kept<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Walk w;w.run();
}
