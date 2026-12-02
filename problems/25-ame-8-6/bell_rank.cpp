// Exact modular Schmidt-rank certificates for the rounded Bell table.
#define BELL_OPT_LIBRARY
#include "bell_opt.cpp"
#include <chrono>
#include <iostream>
#include <stdexcept>

constexpr int phase_denominator = 7 * 13 * 19 * 31;
using Phase = std::array<int, 2>;
using Configuration = std::array<int, 8>;

int base_six_index(const Configuration& sites, int mask) {
    int result = 0;
    for (int site=0; site<8; ++site)
        if (mask & (1<<site)) result = 6*result + sites[site];
    return result;
}

template<int prime>
int residue(int value) {
    int reduced = value % prime;
    return reduced < 0 ? reduced + prime : reduced;
}

template<int prime>
int sixth_root() {
    for (int candidate=2; candidate<prime; ++candidate)
        if (residue<prime>(candidate*candidate-candidate+1)==0) return candidate;
    throw std::runtime_error("no primitive sixth root");
}

struct Entry {
    uint16_t row, column;
    uint8_t turn;
};

std::vector<Entry> tensor_entries(int mask) {
    std::vector<Entry> entries;
    entries.reserve(n*n);
    for (int label=0; label<n; ++label) {
        const auto binary=code(digits(label/81,2),2);
        const auto ternary=code(digits(label%81,3),3);
        for (int input=0; input<n; ++input) {
            auto word=digits(input,6);
            Configuration sites{};
            int turn=0;
            for (int site=0; site<4; ++site) {
                int x2=word[site]/3, x3=word[site]%3;
                sites[2*site+1]=word[site];
                sites[2*site]=3*((x2+binary[site][0])%2)+(x3+ternary[site][0])%3;
                turn+=3*binary[site][1]*x2+2*ternary[site][1]*x3;
            }
            entries.push_back({uint16_t(base_six_index(sites,mask)),
                               uint16_t(base_six_index(sites,255^mask)),
                               uint8_t(turn%6)});
        }
    }
    return entries;
}

template<int prime>
std::vector<int> make_matrix(const std::vector<Entry>& entries,
                             const std::array<Phase,n>& phases) {
    int zeta=sixth_root<prime>();
    if (phase_denominator % prime == 0) throw std::runtime_error("noninvertible denominator");
    int roots[6]={1};
    for (int turn=1; turn<6; ++turn) roots[turn]=residue<prime>(roots[turn-1]*zeta);
    std::vector<int> matrix(n*n);
    for (int label=0; label<n; ++label) {
        auto [a,b]=phases[label];
        const int amplitude=residue<prime>(a+b*zeta);
        for (int input=0; input<n; ++input) {
            auto [row,col,turn]=entries[label*n+input];
            matrix[row*n+col]+=amplitude*roots[turn];
        }
    }
    for (int& value : matrix) value=residue<prime>(value);
    return matrix;
}

template<int prime>
int determinant(std::vector<int> matrix) {
    // Each delayed-reduction entry has magnitude bounded by n*(prime-1)^2.
    // Only pivot rows and factors require modular reduction; the inner loop
    // is exact signed integer multiply/subtract and vectorizes.
    static_assert(int64_t(n)*(prime-1)*(prime-1) < INT32_MAX);
    int inverse[prime]={0,1};
    for (int i=2; i<prime; ++i)
        inverse[i] = prime-(prime/i)*inverse[prime%i]%prime;
    int result=1;
    std::array<int*,n> rows{};
    for (int i=0; i<n; ++i) rows[i]=matrix.data()+i*n;
    for (int k=0; k<n; ++k) {
        int pivot=k;
        while (pivot<n && residue<prime>(rows[pivot][k])==0) ++pivot;
        if (pivot==n) return 0;
        if (pivot!=k) {
            std::swap(rows[k],rows[pivot]);
            result=prime-result;
        }
        int* main_row=rows[k];
        int divisor=residue<prime>(main_row[k]);
        result=residue<prime>(result*divisor);
        int scale=inverse[divisor];
        for (int j=k+1; j<n; ++j)
            main_row[j]=residue<prime>(residue<prime>(main_row[j])*scale);
        for (int i=k+1; i<n; ++i) {
            int* row=rows[i];
            int factor=residue<prime>(row[k]);
            if (factor==0) continue;
            for (int j=k+1; j<n; ++j) row[j]-=factor*main_row[j];
        }
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc!=2) throw std::runtime_error("expected Bell phase table");
    const auto start=std::chrono::steady_clock::now();
    std::ifstream input(argv[1]);
    std::array<Phase,n> phases{};
    for (auto& [a,b]:phases) {
        if (!(input>>a>>b) || std::abs(int64_t(a))>2*phase_denominator ||
            std::abs(int64_t(b))>2*phase_denominator ||
            int64_t(a)*a+int64_t(a)*b+int64_t(b)*b!=int64_t(phase_denominator)*phase_denominator)
            throw std::runtime_error("invalid unit phase");
    }
    std::string extra;
    if (input>>extra) throw std::runtime_error("extra input");
    int nonzero=0;
    for (int mask=1; mask<256; mask+=2) {
        if (__builtin_popcount(unsigned(mask))!=4) continue;
        auto entries=tensor_entries(mask);
        int prime=769, det=determinant<769>(make_matrix<769>(entries,phases));
        if (!det) {
            prime=193;
            det=determinant<193>(make_matrix<193>(entries,phases));
        }
        nonzero+=det!=0;
        std::cout << mask << " " << prime << " " << det << std::endl;
    }
    auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "full-rank cuts " << nonzero << "/35 in " << elapsed << " seconds\n";
    return nonzero==35 ? 0 : 1;
}
