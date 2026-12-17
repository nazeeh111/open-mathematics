// C++17 verifier for the difference-coefficient construction.
// The only input is the table in the manuscript.
// No generated Lean constants, group libraries, or precomputed potentials.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int I = 65, S = 60, N = 256 * S;
constexpr int gf[4][4] = {{0,0,0,0}, {0,1,2,3}, {0,2,3,1}, {0,3,1,2}};
int mult[256][256], linear[S], rank_of[256], singular[256], representative[256];
std::array<int,3> next_vertex[N];
std::array<unsigned char,3> scalar[N], beta[256][S], weights[N];
std::array<std::string,3> coefficient[256];
int potential[N], queue_[N];

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

int det(int x) {
    return gf[x&3][x>>6] ^ gf[(x>>2)&3][(x>>4)&3];
}
int inverse(int x) { return ((x&3)<<6) | (x&60) | (x>>6); }
int vertex(int a, int h) { return S*a + rank_of[h]; }

void setup() {
    std::fill(rank_of, rank_of+256, -1);
    std::fill(singular, singular+256, -1);
    int nh=0, nt=0;
    for (int x=0; x<256; ++x) {
        if (det(x)==1) {
            require(nh<S,"too many linear parts");
            linear[nh]=x;
            rank_of[x]=nh++;
        }
        if (x && !det(x)) singular[x]=nt++;
        for (int y=0; y<256; ++y) {
            int z=0;
            for (int i=0; i<2; ++i) for (int j=0; j<2; ++j) {
                int p=gf[(x>>(4*i))&3][(y>>(2*j))&3];
                int q=gf[(x>>(4*i+2))&3][(y>>(4+2*j))&3];
                z|=(p^q)<<(4*i+2*j);
            }
            mult[x][y]=z;
        }
    }
    require(nh==60 && nt==75,"wrong matrix counts");
    for (int h:linear) {
        require(mult[h][inverse(h)]==I,"inverse test");
        int r=h, k=h;
        for (int i=1; i<=5; ++i) {
            k=mult[47][k];
            if (i<5) require(k!=h,"short orbit");
            r=std::min(r,k);
        }
        require(k==h,"orbit failed to close");
        representative[h]=r;
    }
}

// The middle tag is identically zero, so only two columns are printed.
void read_table(const std::string& path) {
    std::ifstream in(path);
    require(bool(in),"cannot open table or manuscript");
    std::string line;
    int count=0;
    bool in_table=false, finished=false;
    while (std::getline(in,line)) {
        if (line=="\\begin{verbatim}") { in_table=true; continue; }
        if (line=="\\end{verbatim}") { finished=true; break; }
        if (!in_table) continue;
        if (line.empty()) continue;
        std::istringstream fields(line);
        int r; std::string b0,b2,extra;
        require(bool(fields>>r>>b0>>b2),"invalid table row");
        require(!(fields>>extra),"extra column");
        require(r>=0 && r<256 && rank_of[r]>=0 && representative[r]==r,"invalid row index");
        require(coefficient[r][0].empty(),"duplicate row");
        for (auto &z:{b0,b2}) {
            require(z.size()==26 && z[0]<='7',"wrong table width");
            require(z.find_first_not_of("0123456789abcdef")==std::string::npos,"invalid hex");
        }
        coefficient[r]={b0,std::string(26,'0'),b2}; ++count;
    }
    require(count==12 && finished,"incomplete table");
}

int bit(const std::string& z,int i) {
    char c=z[25-i/4];
    int v=(c>='a'? c-'a'+10 : c-'0');
    return (v>>(i%4))&1;
}

void labels() {
    for (int i=0; i<N; ++i) {
        int a=i/S, h=linear[i%S], y=mult[inverse(h)][a];
        next_vertex[i]={vertex(a^h,h),vertex(a,mult[h][45]),vertex(a,mult[h][47])};
        for (int k=0; k<3; ++k) {
            const auto& z=coefficient[representative[h]][k];
            require(!z.empty(),"missing coefficients");
            int c=(k==0 ? (y^(y>>1))&1 : 0);
            int p=0;
            for (int l=0; l<8; ++l) for (int j=l+1; j<8; ++j)
                c^=2*(bit(z,p++) & (y>>l) & (y>>j));
            scalar[i][k]=static_cast<unsigned char>(c);
            if (singular[y]>=0) beta[a][i%S][k]=static_cast<unsigned char>(bit(z,28+singular[y]));
        }
    }
}

void verify_image(int r,int s) {
    int t=r^mult[s][r];
    if (det(t)!=0) throw std::runtime_error("unexpected square");
    for (int i=0; i<N; ++i) {
        int a=i/S, h=linear[i%S], h1=mult[s][h], a1=r^mult[s][a];
        int q1=vertex(a1,h1), q2=vertex(a^t,h), q3=vertex(a1^t,h1);
        for (int k=0; k<3; ++k) {
            int w=scalar[i][k]+scalar[q1][k]+scalar[q2][k]+scalar[q3][k]
                  +2*(beta[t][i%S][k]+beta[t][q1%S][k]);
            weights[i][k]=static_cast<unsigned char>(w%4);
        }
    }
    std::fill(potential,potential+N,-1);
    int root=vertex(0,I);
    queue_[0]=root; potential[root]=0;
    int tail=1;
    for (int pos=0; pos<tail; ++pos) {
        int i=queue_[pos];
        for (int k=0; k<3; ++k) {
            int target=next_vertex[i][k];
            int value=(potential[i]+weights[i][k])%4;
            if (potential[target]<0) {
                potential[target]=value;
                queue_[tail++]=target;
            } else if (potential[target]!=value) {
                throw std::runtime_error("gradient mismatch at image "+std::to_string(r)+","+
                                         std::to_string(s)+" and vertex "+std::to_string(i));
            }
        }
    }
    if (tail!=N) throw std::runtime_error("Cayley graph disconnected");
    for (int i=0; i<N; ++i) {
        int a=i/S, h=linear[i%S];
        if (potential[i]!=potential[vertex(r^mult[s][a],mult[s][h])])
            throw std::runtime_error("potential not invariant under tested image");
    }
}

// Direct check of the obstruction used by the Lean proof. Pack u as a
// two-entry column and lambda in the two high bits of p.
void quotient_tests() {
    require(mult[mult[45][45]][45]==I && mult[mult[mult[47][47]][mult[47][47]]][47]==I,
            "incorrect odd generator");
    for (int z=0; z<256; ++z) if (det(z)) {
        for (int i=1; i<16; ++i)
            require(mult[z][(i&3)|((i&12)<<2)]!=0,"invertible matrix has nonzero kernel");
    }
    for (int p=1; p<64; ++p) {
        int u=(p&3)|((p&12)<<2), lambda=p>>4;
        bool three=false, five=false;
        for (int h:linear) {
            if (h==I) continue;
            int ab=gf[h&3][(h>>2)&3], cd=gf[(h>>4)&3][h>>6];
            int extra=gf[lambda][gf[ab][ab]] | (gf[lambda][gf[cd][cd]]<<4);
            if ((u^mult[h][u]^extra)!=0) continue;
            int h2=mult[h][h], h3=mult[h2][h];
            three|=(h3==I);
            five|=(mult[h3][h2]==I);
        }
        require(!three || !five,"derivation vanished on both odd orders");
    }
    std::cout << "Checked all 63 nonzero derivation parameters.\n";
}

void run() {
    int order4=0, short_=0, good=0;
    for (int s:linear) {
        int sk=I;
        for (int k=0; k<30; ++k) sk=mult[sk][s];
        require(sk==I,"linear part not killed by 30");
        int s2=mult[s][s];
        require(mult[s2][s2]!=I || s2==I,"unexpected order-four linear part");
        if (s2!=I) continue;
        for (int r=0; r<256; ++r) {
            if (s==I && det(r)!=0) {++good;continue;}
            verify_image(r,s);
            if (r==mult[s][r]) ++short_; else ++order4;
        }
    }
    require(order4==3600 && short_==316 && good==180,"wrong case counts");
    int z=4*(scalar[vertex(0,I)][0]+scalar[vertex(I,I)][0])%8;
    require(z==4,"eighth power of the distinguished generator vanished");
    int at=vertex(0,I), sum=0;
    for (int i=0; i<3; ++i) for (int j:{0,0,1}) {
        sum+=scalar[at][j];
        at=next_vertex[at][j];
    }
    require(at==vertex(0,I) && 4*sum%8==4, "mixed cube failed the scalar test");
    std::cout << "Verified " << order4 << " order-four and " << short_
              << " shorter bad images. " << good << " good images.\n"
              << 3LL*N*(order4+short_) << " directed gradient checks, "
              << 1LL*N*(order4+short_) << " orbit checks.\n"
              << "Distinguished eighth power has scalar " << z << " modulo eight.\n"
              << "Fourth power of the mixed cube has scalar " << 4*sum%8 << " modulo eight.\n";
}
}

int main(int argc,char** argv) {
    try {
        require(argc==2,"usage: verify paper.tex");
        setup(); read_table(argv[1]); quotient_tests(); labels(); run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
