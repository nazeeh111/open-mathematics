// Exhaustive modular delay lift for the specified three-exception words at n=130.
// Product in peeling order: D^g R(q) ... D^g R(q) e1; all gaps positive.
// q -> -q sends (A,B) -> (A,-B), so normalize the two endpoint signs positive.
// Both endpoint magnitude orders are enumerated. No other sign quotient is used.
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

constexpr int N = 130, DEGREE = N - 1, GATES = 9, DENOMINATOR = 40;
constexpr int MAX_MODULUS = 256, MAX_VARIABLES = 8;
struct Gate { int numerator, denominator; };
struct Level { uint64_t generated=0, feasible=0, passed=0; };
struct Lift { unsigned mask; int delta; };
struct Word {
    std::array<Gate,GATES> gates;
    std::array<int,GATES> group;
    std::array<int,MAX_VARIABLES> weight{};
    int variables=0, interior=0, left=0, order=0, signs=0;
    mutable std::array<std::vector<Lift>,512> liftCache;
};
std::array<Level,9> totals;
uint64_t witnesses=0;
int maxModulus=256;

Word makeWord(int h,int left,int order,int signs) {
    Word w;w.interior=h;w.left=left;w.order=order;w.signs=signs;
    int bit=0,index=0;
    auto sign=[&](){return (signs>>(bit++))&1 ? -1:1;};
    for(int i=0;i<left;++i)w.gates[index++]={sign(),1};
    int a=index;w.gates[index++]=order?Gate{3,4}:Gate{1,2};
    int middleSign=0;
    if(h){middleSign=sign();w.gates[index++]={middleSign,1};}
    w.gates[index++]={sign(),5};
    if(h)w.gates[index++]={-middleSign,1};
    int b=index;w.gates[index++]=order?Gate{1,2}:Gate{3,4};
    while(index<GATES)w.gates[index++]={sign(),1};
    // Internal delays a...c...b are reflection paired. g[j] precedes gate j.
    std::array<int,GATES> labels;for(int j=0;j<GATES;++j)labels[j]=j;
    for(int j=0;j<=h;++j)labels[b-j]=labels[a+1+j];
    std::array<int,GATES> map;map.fill(-1);
    for(int j=0;j<GATES;++j){
        int label=labels[j];
        if(map[label]<0)map[label]=w.variables++;
        w.group[j]=map[label];++w.weight[w.group[j]];
    }
    if(index!=GATES||w.weight[0]!=1||w.variables!=8-h||bit!=7-h)std::abort();
    return w;
}

bool folded(const Word& word,const std::array<int,MAX_VARIABLES>& residues,int modulus,
            std::array<int,MAX_MODULUS>* finalA=nullptr,
            std::array<int,MAX_MODULUS>* finalB=nullptr) {
    std::array<int,MAX_MODULUS>a{},b{},temporary{};a[0]=1;
    for(int gate=GATES-1;gate>=0;--gate){
        int u=word.gates[gate].numerator,d=word.gates[gate].denominator;
        int gap=residues[word.group[gate]]%modulus;
        for(int j=0;j<modulus;++j){
            int oldA=a[j],oldB=b[j];
            a[j]=d*oldA-u*oldB;
            temporary[(j+gap)%modulus]=u*oldA+d*oldB;
        }
        for(int j=0;j<modulus;++j)b[j]=temporary[j];
    }
    for(int j=0;j<modulus;++j){
        if(a[j]%DENOMINATOR||b[j]%DENOMINATOR)return false;
        a[j]/=DENOMINATOR;b[j]/=DENOMINATOR;
        int capacity=j<N?(N-1-j)/modulus+1:0;
        int magnitude=std::abs(a[j])+std::abs(b[j]);
        if(magnitude>capacity||(magnitude-capacity)%2)return false;
    }
    if(finalA)*finalA=a;if(finalB)*finalB=b;
    return true;
}

void outputWitness(const Word& w,const std::array<int,MAX_VARIABLES>& residues){
    std::array<int,MAX_MODULUS>a,b;
    if(!folded(w,residues,256,&a,&b))std::abort();
    for(int k=1;k<N;++k){int corr=0;for(int j=0;j+k<N;++j)corr+=a[j]*a[j+k]+b[j]*b[j+k];if(corr)std::abort();}
    ++witnesses;
    std::cout<<"{\"type\":\"witness\",\"h\":"<<w.interior<<",\"left\":"<<w.left
             <<",\"order\":"<<w.order<<",\"signs\":"<<w.signs<<",\"gaps\":[";
    for(int j=0;j<GATES;++j){if(j)std::cout<<',';std::cout<<residues[w.group[j]];}
    std::cout<<"],\"X\":\"";for(int j=0;j<N;++j)std::cout<<(a[j]+b[j]==1?'+':'-');
    std::cout<<"\",\"Y\":\"";for(int j=0;j<N;++j)std::cout<<(a[j]-b[j]==1?'+':'-');
    std::cout<<"\"}\n"<<std::flush;
}

void descend(const Word& w,std::array<int,MAX_VARIABLES>& residues,int modulus,int level){
    if(modulus>=maxModulus){if(modulus>=N)outputWitness(w,residues);return;}
    int next=2*modulus,base=0;
    for(int j=0;j<w.variables;++j)base+=w.weight[j]*residues[j];
    int target=((DEGREE-base)/modulus)&1;
    auto original=residues;
    int zeroMask=0,minimumBase=0;
    for(int j=0;j<w.variables;++j){
        if(!original[j])zeroMask|=1<<j;
        minimumBase+=w.weight[j]*(original[j]?original[j]:next);
    }
    // The positive representative changes by +M, except zero changes 2M->M.
    // Cache these signed increments before materializing child residue vectors.
    auto& lifts=w.liftCache[2*zeroMask+target];
    if(lifts.empty())for(unsigned bits=0;bits<(1u<<(w.variables-1));++bits){
        unsigned full=bits<<1;int parity=0,delta=0;
        for(int j=1;j<w.variables;++j)parity^=((w.weight[j]&1)&((full>>j)&1));
        full|=target^parity;
        for(int j=0;j<w.variables;++j)if((full>>j)&1)
            delta+=w.weight[j]*((zeroMask>>j)&1?-1:1);
        lifts.push_back({full,delta});
    }
    for(auto lift:lifts){
        ++totals[level+1].generated;
        int minimum=minimumBase+modulus*lift.delta;
        if(minimum>DEGREE)continue;
        for(int j=0;j<w.variables;++j)residues[j]=original[j]+modulus*((lift.mask>>j)&1);
        ++totals[level+1].feasible;
        if(!folded(w,residues,next))continue;
        ++totals[level+1].passed;
        descend(w,residues,next,level+1);
    }
    residues=original;
}

int probe(int argc,char**argv){
    if(argc<6)return 2;
    int h=std::stoi(argv[2]),left=std::stoi(argv[3]),order=std::stoi(argv[4]),signs=std::stoi(argv[5]);
    if(h<0||h>1||left<0||left>6-2*h||order<0||order>1||signs<0||signs>=(1<<(7-h)))return 2;
    Word w=makeWord(h,left,order,signs);
    if(argc!=6+w.variables)return 2;
    std::array<int,MAX_VARIABLES>residues{};int sum=0;
    for(int j=0;j<w.variables;++j){residues[j]=std::stoi(argv[6+j]);if(residues[j]<1)return 2;sum+=w.weight[j]*residues[j];}
    if(sum!=DEGREE)return 2;
    std::cout<<"[";for(int modulus=1;modulus<=256;modulus*=2){if(modulus>1)std::cout<<',';std::cout<<(folded(w,residues,modulus)?"true":"false");}
    std::cout<<"]\n";return 0;
}

int main(int argc,char**argv){
    if(argc>1&&std::string(argv[1])=="--probe")return probe(argc,argv);
    int limit=argc>2?std::stoi(argv[2]):2432;
    int start=argc>3?std::stoi(argv[3]):0,seen=0;
    maxModulus=argc>1?std::stoi(argv[1]):256;
    if(maxModulus<1||maxModulus>256||(maxModulus&(maxModulus-1))||limit<0||start<0||start>2432)return 2;
    auto begin=std::chrono::steady_clock::now();int words=0;
    for(int h=0;h<=1;++h)for(int left=0;left<=6-2*h;++left)for(int order=0;order<2;++order){
        for(int signs=0;signs<(1<<(7-h));++signs){
            if(seen++<start)continue;
            if(words>=limit)goto done;
            Word w=makeWord(h,left,order,signs);std::array<int,MAX_VARIABLES>residues{};
            ++totals[0].generated;++totals[0].feasible;
            if(folded(w,residues,1)){++totals[0].passed;descend(w,residues,1,0);}
            ++words;
            if(words%64==0)std::cerr<<"completed_words "<<words<<'\n'<<std::flush;
        }
    }
 done:
    std::cout<<"{\"type\":\"summary\",\"start_word\":"<<start<<",\"end_word\":"<<start+words<<",\"words\":"<<words<<",\"max_modulus\":"<<maxModulus
             <<",\"witnesses\":"<<witnesses<<",\"seconds\":"
             <<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<",\"levels\":[";
    for(int level=0,modulus=1;modulus<=maxModulus;modulus*=2,++level){
        if(level)std::cout<<',';auto s=totals[level];
        std::cout<<"{\"modulus\":"<<modulus<<",\"generated\":"<<s.generated
                 <<",\"lift_feasible\":"<<s.feasible<<",\"fold_passed\":"<<s.passed<<'}';
    }
    std::cout<<"]}\n";
}
