// Exact balanced-cut Schmidt ranks for a FIVEZ1LE tensor.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int dimension = 1296;
constexpr int qutrit_rows = 6561;

int popcount(int mask) { return __builtin_popcount(unsigned(mask)); }

struct Pauli { int x, z; };

Pauli generator(int a, int x_constant, int z_constant) {
    int twisted = ((2*a)&7) ^ ((a&4) ? 3 : 0);
    Pauli p{};
    for (int site=0; site<8; ++site) {
        p.x |= (x_constant ^ (popcount(a&site)&1)) << site;
        p.z |= (z_constant ^ (popcount(twisted&site)&1)) << site;
    }
    return p;
}

struct Orbital { int column=-1, phase=0; };

std::array<Orbital,256> basis_orbits() {
    std::array<Orbital,256> assignments{};
    const std::array<Pauli,5> generators{
        generator(1,0,0), generator(2,0,0), generator(4,0,0),
        generator(0,1,0), generator(0,0,1),
    };
    int column=0;
    // Breadth-first propagation of stabilizer eigenvector ratios. The last
    // generator is diagonal and removes the odd-weight seeds.
    for (int seed=0; seed<256; ++seed) {
        if (assignments[seed].column>=0 || (popcount(seed)&1)) continue;
        std::vector<int> orbit{seed};
        assignments[seed]={column,0};
        for (size_t k=0; k<orbit.size(); ++k) {
            int source=orbit[k];
            for (auto p : generators) {
                int target=source^p.x;
                int phase=(assignments[source].phase+popcount(p.x&p.z)+2*popcount(p.z&source))%4;
                auto& target_state=assignments[target];
                if (target_state.column<0) {
                    target_state={column,phase};
                    orbit.push_back(target);
                } else if (target_state.column!=column || target_state.phase!=phase) {
                    throw std::runtime_error("inconsistent stabilizer orbit");
                }
            }
        }
        if (orbit.size()!=16) throw std::runtime_error("incorrect orbit size");
        ++column;
    }
    if (column!=8) throw std::runtime_error("incorrect stabilizer basis dimension");
    return assignments;
}

using Gaussian = std::array<int,2>;
using Coefficients = std::array<std::array<Gaussian,8>,qutrit_rows>;

Coefficients read_coefficients(const char* path) {
    std::ifstream input(path,std::ios::binary);
    char header[8];
    if (!input.read(header,8) || std::string(header,8)!="FIVEZ1LE")
        throw std::runtime_error("invalid FIVEZ1LE header");
    Coefficients coefficients{};
    for (auto& row : coefficients) for (auto& gaussian : row) for (auto& value : gaussian) {
        int lo=input.get(), hi=input.get();
        if (lo<0 || hi<0) throw std::runtime_error("short coefficient file");
        value=lo+256*hi;
        if (value>=32768) value-=65536;
    }
    if (input.get()!=EOF) throw std::runtime_error("trailing data");
    return coefficients;
}

template<int prime>
int residue(int value) {
    int result=value%prime;
    return result<0 ? result+prime : result;
}

template<int prime>
int gaussian_root() {
    for (int x=2; x<prime; ++x)
        if (residue<prime>(x*x+1)==0) return x;
    throw std::runtime_error("missing square root of -1");
}

struct Coordinates {
    std::array<int,8> row_bit{}, col_bit{};
    std::array<int,8> row_trit{}, col_trit{};
};

Coordinates coordinates(int mask) {
    Coordinates powers;
    int row=1, col=1;
    for (int site=0; site<8; ++site) {
        if ((mask>>site)&1) {
            powers.row_bit[site]=3*row;
            powers.row_trit[site]=row;
            row*=6;
        } else {
            powers.col_bit[site]=3*col;
            powers.col_trit[site]=col;
            col*=6;
        }
    }
    return powers;
}

template<int prime>
std::vector<int> matrix(int mask, const Coefficients& coef, const std::array<Orbital,256>& basis) {
    const int i=gaussian_root<prime>();
    const std::array<int,4> roots{1,i,-1,-i};
    auto p=coordinates(mask);
    std::vector<int> result(dimension*dimension);
    for (int trits=0; trits<qutrit_rows; ++trits) {
        int row_trit=0,col_trit=0;
        for (int t=trits,site=0; site<8; ++site,t/=3) {
            row_trit+=(t%3)*p.row_trit[site];
            col_trit+=(t%3)*p.col_trit[site];
        }
        for (int bits=0; bits<256; ++bits) {
            auto [column,phase]=basis[bits];
            if (column<0) continue;
            int row=row_trit,col=col_trit;
            for (int site=0; site<8; ++site) if ((bits>>site)&1) {
                row+=p.row_bit[site];
                col+=p.col_bit[site];
            }
            auto [real,imag]=coef[trits][column];
            result[row*dimension+col]=residue<prime>(roots[phase]*residue<prime>(real+i*imag));
        }
    }
    return result;
}

template<int prime>
int determinant(std::vector<int> data) {
    static_assert(int64_t(dimension)*(prime-1)*(prime-1)<std::numeric_limits<int>::max());
    std::array<int,prime> inverse{};
    inverse[1]=1;
    for (int x=2; x<prime; ++x)
        inverse[x]=prime-(prime/x)*inverse[prime%x]%prime;
    std::array<int*,dimension> rows{};
    for (int i=0; i<dimension; ++i) rows[i]=data.data()+i*dimension;

    int result=1;
    for (int k=0; k<dimension; ++k) {
        int pivot=k;
        while (pivot<dimension && residue<prime>(rows[pivot][k])==0) ++pivot;
        if (pivot==dimension) return 0;
        if (pivot!=k) {
            std::swap(rows[k],rows[pivot]);
            result=prime-result;
        }
        int* main=rows[k];
        const int diagonal=residue<prime>(main[k]);
        result=residue<prime>(result*diagonal);
        const int scale=inverse[diagonal];
        for (int j=k+1; j<dimension; ++j)
            main[j]=residue<prime>(residue<prime>(main[j])*scale);
        for (int i=k+1; i<dimension; ++i) {
            int* row=rows[i];
            const int factor=residue<prime>(row[k]);
            if (!factor) continue;
            for (int j=k+1; j<dimension; ++j) row[j]-=factor*main[j];
        }
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc!=2) throw std::runtime_error("expected FIVEZ1LE tensor file");
    const auto start=std::chrono::steady_clock::now();
    const auto basis=basis_orbits();
    const auto coefficients=read_coefficients(argv[1]);
    int full_rank=0;
    std::cout << "mask\tprime\ti_image\tdeterminant\n";
    for (int mask=1; mask<256; mask+=2) {
        if (popcount(mask)!=4) continue;
        int p=769, root=gaussian_root<769>();
        int det=determinant<769>(matrix<769>(mask,coefficients,basis));
        if (det==0) {
            p=193;
            root=gaussian_root<193>();
            det=determinant<193>(matrix<193>(mask,coefficients,basis));
        }
        full_rank+=det!=0;
        std::cout << mask << "\t" << p << "\t" << root << "\t" << det << "\n";
    }
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cerr << "full-rank cuts " << full_rank << "/35 in " << seconds << " seconds\n";
    return full_rank==35 ? 0 : 1;
}
