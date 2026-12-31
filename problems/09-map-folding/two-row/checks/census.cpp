// Compare every compass word with the set projected from all legal orders.
// The optional "-" argument reads one word per line, including the empty word.
#include "interval.hpp"
#include <fstream>
#include <iostream>
#include <unordered_set>

int main(int argc, char **argv) {
    if (argc==2 && std::string(argv[1])=="-") {
        std::string s;
        while (std::getline(std::cin,s)) {
            auto pair=mapfold::stations(s);
            std::cout<<pair.first<<' '<<pair.second<<'\n';
        }
        return 0;
    }
    if (argc!=3) return 2;
    int n=std::stoi(argv[1]);
    if (n<1 || n>11) return 2;
    std::ifstream input(argv[2]);
    if (!input) return 2;
    std::string s;
    std::unordered_set<std::string> valid;
    while (std::getline(input,s)) {
        if (int(s.size())!=n-1 || !valid.insert(s).second) return 2;
    }
    if (valid.empty()) return 2;
    int yes=0, count=1<<(2*(n-1));
    for (int id=0; id<count; ++id) {
        s.clear();
        for (int i=0; i<n-1; ++i) s+="NESW"[(id>>(2*i))&3];
        bool verdict = mapfold::stations(s).first!=-1;
        if (verdict != (valid.count(s)==1)) {
            std::cerr<<"Disagreement at "<<s<<'\n';
            return 1;
        }
        yes+=verdict;
    }
    if (yes!=int(valid.size())) return 1;
    std::cout<<"n="<<n<<" tested="<<count<<" yes="<<yes<<" no="<<count-yes<<'\n';
}
