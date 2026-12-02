// Replay exact cut-purity excesses for amplitudes (a+b*zeta)/(36*D)
// in the normalized Bell-code basis, with zeta=exp(i*pi/3).
#define BELL_OPT_LIBRARY
#include "bell_opt.cpp"
#include <iostream>
#include <stdexcept>

using Wide = __int128_t;
using Integer = int64_t;
constexpr Integer denominator = 7 * 13 * 19 * 31;

std::string decimal(Wide x) {
    if (x == 0) return "0";
    std::string value;
    while (x > 0) {
        value.push_back('0' + int(x % 10));
        x /= 10;
    }
    std::reverse(value.begin(),value.end());
    return value;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("expected a file of 1296 integer pairs");
    std::ifstream input(argv[1]);
    std::array<Integer,n> a{}, b{};
    for (int i=0; i<n; ++i) {
        if (!(input >> a[i] >> b[i]) || a[i] < -2*denominator || a[i] > 2*denominator ||
            b[i] < -2*denominator || b[i] > 2*denominator ||
            a[i]*a[i] + a[i]*b[i] + b[i]*b[i] != denominator*denominator)
            throw std::runtime_error("invalid unit phase");
    }
    std::string extra;
    if (input >> extra) throw std::runtime_error("extra input");
    Wide common = Wide(n)*n*denominator*denominator*denominator*denominator;
    Wide worst=0, total=0;
    int perfect=3; // two intact pairs on both sides, unimodular phases
    for (const auto& cut : build()) {
        Wide numerator=0;
        for (size_t start=0; start<cut.old.size(); start+=cut.width) {
            Integer u=0, v=0;
            for (int i=0; i<cut.width; ++i) {
                int c=cut.old[start+i], packed=cut.packed[start+i], e=packed&2047;
                Integer r=a[e]*(a[c]+b[c])+b[e]*b[c], s=b[e]*a[c]-a[e]*b[c];
                for (int turn=0; turn<(packed>>11); ++turn) {
                    Integer next=-s;
                    s=r+s;
                    r=next;
                }
                u+=r;
                v+=s;
            }
            numerator+=Wide(u)*u+Wide(u)*v+Wide(v)*v;
        }
        if (cut.width==36) numerator*=36;
        total+=numerator;
        worst=std::max(worst,numerator);
        perfect+=numerator==0;
        std::cout << cut.mask << " " << decimal(numerator) << "\n";
    }
    if (perfect != 3 || worst*50 >= common*31 || total >= 20*common)
        throw std::runtime_error("the supplied table misses the certified purity bounds");
    std::cout << "denominator " << decimal(common) << "\ntotal " << decimal(total)
              << "\nworst " << decimal(worst) << "\nperfect " << perfect << "\n";
}
