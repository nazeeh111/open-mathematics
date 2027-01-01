// Full enumeration of rank-six minors, independent of the modular proof.
// C++17 with a signed 128-bit integer type. No floating-point arithmetic.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <string>
using I = __int128;
using Row = std::array<long long, 6>;
using Triple = std::array<long long, 20>;

std::string decimal(I value) {
    std::string digits;
    do {
        digits.push_back(char('0'+value%10));
        value /= 10;
    } while (value);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

int main() {
    int n;
    if (!(std::cin>>n) || n<6 || n>100) return 2;
    std::vector<Row> a(n);
    for(auto& row:a) for(auto& x:row)
        if(!(std::cin>>x) || x < -1000 || x>1000) return 2;
    std::string extra;
    if(std::cin>>extra) return 2;

    // For each increasing triple of rows record its 20 signed 3-minors.
    // Each is at most 6*1000^3. The complement of triple t of the
    // coordinate positions in lexicographic order has index 19-t.
    std::vector<Triple> prefix, suffix;
    std::vector<int> offset(n*n);
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
        offset[i*n+j]=int(prefix.size());
        for(int k=j+1;k<n;++k) {
            Triple u{},v{};
            int t=0;
            for(int x=0;x<6;++x) for(int y=x+1;y<6;++y) for(int z=y+1;z<6;++z) {
                long long d = a[i][x]*(a[j][y]*a[k][z]-a[j][z]*a[k][y])
                            - a[i][y]*(a[j][x]*a[k][z]-a[j][z]*a[k][x])
                            + a[i][z]*(a[j][x]*a[k][y]-a[j][y]*a[k][x]);
                u[t]=((x+y+z-3)%2 ? -d:d);
                v[19-t]=d;
                ++t;
            }
            prefix.push_back(u);
            suffix.push_back(v);
        }
    }
    I low=I(1)<<90, high=0;
    unsigned long long count=0,zeros=0,ones=0,peaks=0;
    for(int i=0;i<n-5;++i) for(int j=i+1;j<n-4;++j)
    for(int k=j+1;k<n-3;++k) {
        const auto& u=prefix[offset[i*n+j]+k-j-1];
        for(int l=k+1;l<n-2;++l) for(int m=l+1;m<n-1;++m) {
            auto it=suffix.begin()+offset[l*n+m];
            for(int r=m+1;r<n;++r,++it) {
                // Laplace expansion in the first three rows. The absolute
                // sum is <= 20*36*1000^6 < 2^70, including all partial sums.
                I w=0;
                for(int s=0;s<20;++s) w+=I(u[s])*(*it)[s];
                if(w<0) w=-w;
                if(w<low) low=w;
                if(w>high) {high=w;peaks=0;}
                peaks+=(w==high);
                zeros+=(w==0);
                ones+=(w==1);
                ++count;
            }
        }
    }
    std::cout<<count<<" "<<zeros<<" "<<decimal(low)<<" "<<decimal(high)
             <<" "<<ones<<" "<<peaks<<"\n";
    return 0;
}
