// A rank witness on the kernel of sampled rows, using sparse cyclotomic lifts.
#pragma once
struct FusionSample {
    std::vector<int> loc;
    std::array<int,4> u,v;
};

constexpr long long large_prime=1000000009;

inline long long power_mod(long long base,long long exponent){
    long long result=1;
    while(exponent){
        if(exponent%2)result=result*base%large_prime;
        base=base*base%large_prime;
        exponent/=2;
    }
    return result;
}

inline const auto& certified_roots(){
    static const auto table=[]{
        for(long long k=2;k*k<=large_prime;++k)
            if(large_prime%k==0)throw std::runtime_error("composite certificate modulus");
        static_assert(144LL*216*144*216<large_prime);
        std::array<long long,6> values{};
        long long g=1;
        for(int b=2;g==1 || g*g%large_prime==1 || power_mod(g,3)!=large_prime-1;++b)
            g=power_mod(b,(large_prime-1)/6);
        values[0]=1;
        for(int i=1;i<6;++i)values[i]=values[i-1]*g%large_prime;
        if((g*g-g+1)%large_prime)throw std::runtime_error("bad large-field root");
        return values;
    }();
    return table;
}

inline long long exact_entry(int d,int e,const FusionSample& s,int index){
    const auto& zeta=certified_roots();
    int a=index/36,b=index/9%4,delta=index%9;
    int x=3*(a/2)+delta/3,y=3*(a%2)+delta%3,X=3*(b/2),Y=3*(b%2);
    int h=1002;
    for(int k=0;k<4;++k){
        int j=s.loc[k];
        h+=phase[d][j][x][s.u[k]]-phase[d][j][X][s.v[k]]
           +phase[e][j][y][s.u[k]]-phase[e][j][Y][s.v[k]];
    }
    long long val=zeta[h%6];
    for(int n=0;n<3 && val;++n){
        int j=s.loc[n+4];
        long long sum=0;
        for(int digit=0;digit<6;++digit){
            int exponent=1002+phase[d][j][x][digit]-phase[d][j][X][digit]
                             +phase[e][j][y][digit]-phase[e][j][Y][digit];
            for(int k=0;k<4;++k)
                exponent+=phase[s.loc[k]][j][s.u[k]][digit]-phase[s.loc[k]][j][s.v[k]][digit];
            sum+=zeta[exponent%6];
        }
        val=val*(sum%large_prime)%large_prime;
    }
    return val;
}

inline bool twirl_certificate(int d,int e,const std::array<Basis,9>& basis,
                              const std::array<std::vector<FusionSample>,9>& selected){
    const auto& zeta=certified_roots();
    std::vector<std::pair<int,int>> active;
    bool bit_paulis[16]={};
    bool all_lifts=true;
    for(int f=0;f<9;++f){
        std::array<bool,144> support{};
        for(int j=0;j<144;++j)if(!basis[f][j][j]){
            Row v{};
            v[j]=1;
            for(int i=143;i>=0;--i)if(basis[f][i][i]){
                int dot=0;
                for(int k=i+1;k<144;++k)dot+=basis[f][i][k]*v[k];
                v[i]=(7-dot%7)%7;
            }
            // Test the sixth-root lift of the finite-field vector. Distinct
            // free coordinates make the successfully lifted basis independent.
            bool valid=true;
            for(const auto& row:selected[f]){
                long long sum=0;
                for(int k=0;k<144;++k)if(v[k]){
                    int exponent=int(std::find(roots,roots+6,v[k])-roots);
                    sum+=exact_entry(d,e,row,k)*zeta[exponent]%large_prime;
                }
                if(sum%large_prime){valid=false;break;}
            }
            if(!valid){
                all_lifts=false;
                support.fill(true);
                break;
            }
            // Exact binary Walsh expansion separately at each ternary
            // displacement and frequency. Each test sums at most four roots.
            for(int delta=0;delta<9;++delta)for(int x=0;x<4;++x)for(int z=0;z<4;++z){
                if(!f && !delta && !x && !z)continue;
                long long sum=0;
                for(int a=0;a<4;++a){
                    int b=a^x;
                    int entry=v[(4*a+b)*9+delta];
                    if(!entry)continue;
                    int exp=int(std::find(roots,roots+6,entry)-roots);
                    sum+=(__builtin_popcount(unsigned(a&z))%2 ? -1:1)*zeta[exp];
                }
                if(sum%large_prime)bit_paulis[4*x+z]=true;
            }
            // Remove the scalar part from this lift. Equality of two root
            // entries in F7 is equality of these chosen lifts over C.
            for(int k=0;k<144;++k){
                int scalar=(!f && k%45==0)?v[0]:0;
                if(v[k]!=scalar)support[k]=true;
            }
        }
        for(int k=0;k<144;++k)if(support[k])active.emplace_back(f,k);
    }
    for(int t=0;t<9;++t)for(int s=0;s<9;++s)for(int p=0;p<27;++p){
        int angle[]={0,p/9,p/3%3,p%3};
        bool kills=true;
        for(auto [f,k]:active){
            int a=k/36,b=k/9%4,delta=k%9;
            int exponent=(f/3)*(t/3)+(f%3)*(t%3)-(delta/3)*(s/3)
                         -(delta%3)*(s%3)+angle[b]-angle[a];
            if(exponent%3==0){kills=false;break;}
        }
        if(kills){
            std::fprintf(stderr,"lifted twirl %d %d: shift %d character %d phases %d (%zu coordinates)\n",
                         d,e,t,s,p,active.size());
            return true;
        }
    }
    if(all_lifts){
        // The conjugation action of two binary Paulis always commutes,
        // so averaging its four elements projects onto the joint centralizer.
        for(int g=1;g<16;++g)for(int h=g+1;h<16;++h){
            bool kills=true;
            for(int p=0;p<16;++p)if(bit_paulis[p]){
                auto pairs=[p](int k){
                    return __builtin_popcount(unsigned(((p/4)&(k%4))^((p%4)&(k/4))))%2;
                };
                if(!pairs(g) && !pairs(h))kills=false;
            }
            if(kills){
                std::fprintf(stderr,"binary twirl %d %d: Pauli labels %d %d\n",d,e,g,h);
                return true;
            }
        }
    }
    // If every fixed-binary principal block is a scalar 9x9 identity,
    // positivity and nonzero trace make at least one such block invertible.
    for(auto [f,k]:active)
        if(k/36==k/9%4 && (f || k%9))return false;
    std::fprintf(stderr,"binary principal block %d %d\n",d,e);
    return true;
}
