// Exact binary elimination in divided-square coordinates. Input: prepare.py.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <algorithm>
#include <queue>
#include <vector>

using Word = std::uint64_t;
struct Vec {
    Word lo=0, hi=0;
    Vec operator^(Vec b) const {return {lo^b.lo,hi^b.hi};}
    bool bit(int k) const {return k<64 ? (lo>>k)&1 : (hi>>(k-64))&1;}
    bool empty() const {return !(lo|hi);}
};
constexpr int d=113, dim=d*(d+1)/2, words=(dim+63)/64;
using Matrix=std::array<Vec,d>;
using Row=std::array<Word,words+1>;
Vec unit(int i) {return i<64 ? Vec{Word(1)<<i,0}:Vec{0,Word(1)<<(i-64)};}
Vec input(){Vec v;std::cin>>v.lo>>v.hi;return v;}
Matrix read_matrix(){Matrix m;for(auto &v:m)v=input();return m;}
Vec act(Matrix const&m,Vec x){
    Vec y{};
    for(Word a=x.lo;a;a&=a-1)y=y^m[__builtin_ctzll(a)];
    for(Word a=x.hi;a;a&=a-1)y=y^m[64+__builtin_ctzll(a)];
    return y;
}
struct Term {Vec a,b; bool square;};
Term sq(Vec a){return {a,{},true};}
Term polar(Vec a,Vec b){return {a,b,false};}
using Expr=std::vector<Term>;
Word mask(int n){return n==64 ? ~Word(0) : (Word(1)<<n)-1;}
void prefix(Row &r,int j,Vec v){
    // Store entries (i,j), 0<=i<=j, in consecutive triangular blocks.
    int offset=j*(j+1)/2, k=offset/64, s=offset%64;
    Word a=v.lo&mask(std::min(j+1,64));
    Word b=j>=64 ? v.hi&mask(j-63):0;
    r[k]^=a<<s;
    if(s)r[k+1]^=a>>(64-s);
    if(b){r[k+1]^=b<<s;if(s)r[k+2]^=b>>(64-s);}
}
Row encode(Expr const&e){
    Row r{};
    for(auto t:e)for(int j=0;j<d;++j){
        Vec a{};
        if(t.square){if(t.a.bit(j))a=t.a;}
        else {if(t.b.bit(j))a=t.a;if(t.a.bit(j))a=a^t.b;}
        if(!a.empty())prefix(r,j,a);
    }
    assert(r[words]==0);
    return r;
}
struct Span {
    std::vector<Row> rows=std::vector<Row>(dim);
    std::array<bool,dim> present{};
    int rank=0;
    bool reduce(Row r,bool insert){
        for(int w=words-1;w>=0;--w)while(r[w]){
            int p=64*w+63-__builtin_clzll(r[w]);
            if(!present[p]){
                if(insert){rows[p]=r;present[p]=true;++rank;}
                return true;
            }
            auto const &b=rows[p];
            for(int k=0;k<=w;++k)r[k]^=b[k];
        }
        return false;
    }
};
void save(Span const&s,char const*filename){
    int count=dim-s.rank, bytes=(count+7)/8;
    std::vector<std::vector<unsigned char>> proj(dim,std::vector<unsigned char>(bytes));
    std::ofstream out(filename,std::ios::binary);
    auto header=[&](int x){for(int i=0;i<4;++i)out.put(char((x>>(8*i))&255));};
    header(dim);header(count);
    int free=0;
    for(int i=0;i<dim;++i){
        auto &v=proj[i];
        if(!s.present[i]){v[free/8]=1<<(free%8);++free;}
        else for(int k=0;k<=i/64;++k){
            Word a=s.rows[i][k];
            if(k==i/64)a^=Word(1)<<(i%64);
            for(;a;a&=a-1){
                int j=64*k+__builtin_ctzll(a);assert(j<i);
                for(int l=0;l<bytes;++l)v[l]^=proj[j][l];
            }
        }
        out.write(reinterpret_cast<char const*>(v.data()),bytes);
    }
    assert(free==count&&out.good());
}
int main(int argc,char**argv){
    bool literal=false;char const* output=nullptr;
    for(int i=1;i<argc;++i){
        if(std::string(argv[i])=="--literal")literal=true;
        else if(std::string(argv[i])=="--output" && i+1<argc)output=argv[++i];
        else return 2;
    }
    int n,gcount,norms,invs;std::cin>>n>>gcount>>norms>>invs;
    assert(n==d&&gcount==3);
    std::vector<Matrix> action;for(int j=0;j<gcount;++j)action.push_back(read_matrix());
    if(literal)std::reverse(action.begin(),action.end());
    Span span;std::queue<Expr> todo;
    auto impose=[&](Expr e){if(span.reduce(encode(e),true))todo.push(std::move(e));};
    for(int c=0;c<norms+invs;++c){
        int id,count;std::cin>>id>>count;Matrix m=read_matrix(), delta{}, delta2{};
        for(int i=0;i<d;++i){delta[i]=m[i]^unit(i);delta2[i]=act(m,delta[i])^delta[i];}
        if(literal){
            if(c<norms){
                for(int i=d-1;i>=0;--i)for(int j=i;j>=0;--j){
                    Vec x=unit(i),y=unit(j);Expr e;
                    for(int k=0;k<4;++k){
                        e.push_back(i==j?sq(x):polar(x,y));
                        x=act(m,x);y=act(m,y);
                    }
                    impose(std::move(e));
                }
            }else{
                Vec u=input();impose({sq(u)});
                for(int i=d-1;i>=0;--i){
                    impose({sq(u^delta[i])});
                    for(int j=i-1;j>=0;--j)impose({sq(u^delta[i]^delta[j])});
                }
            }
        }else if(c<norms){
            for(int i=0;i<d;++i){
                assert((act(m,delta2[i])^delta2[i]).empty());
                impose({polar(delta[i],delta2[i])});
                for(int j=0;j<i;++j)
                    impose({polar(delta[i],delta2[j]),polar(delta[j],delta2[i])});
            }
        }else{
            Vec u=input();impose({sq(u)});
            for(int i=0;i<d;++i){
                assert(delta2[i].empty());
                impose({sq(delta[i]),polar(u,delta[i])});
                for(int j=0;j<i;++j)impose({polar(delta[i],delta[j])});
            }
        }
        std::cout<<"representative "<<id<<" size "<<count<<" cumulative rank "<<span.rank<<std::endl;
    }
    Vec target=input();assert(std::cin && !target.empty());
    std::cout<<"before invariant closure "<<span.rank<<std::endl;
    while(!todo.empty()){
        Expr e=std::move(todo.front());todo.pop();
        for(auto const &m:action){
            Expr f=e;
            for(auto &t:f){t.a=act(m,t.a);if(!t.square)t.b=act(m,t.b);}
            impose(std::move(f));
        }
    }
    if(output)save(span,output);
    std::cout<<"dimension "<<dim<<" relation rank "<<span.rank<<" quotient "<<dim-span.rank
             <<" target survives "<<span.reduce(encode({sq(target)}),false)<<std::endl;
}
