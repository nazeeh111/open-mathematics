// Read simple triangulations in plantri's ASCII rotation format.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
Mask bit(int v) { return Mask{1} << v; }
void require(bool test) { if (!test) throw std::runtime_error("invalid input or cycle"); }

struct Search {
    const std::vector<Mask>& faces;
    std::vector<Mask>& covered;
    std::vector<Mask> cells, adj;
    std::vector<std::vector<int>> caps;
    std::vector<int> order;
    int first, contact_size;
    bool boundary, complete = false;

    Search(const std::vector<Mask>& f, std::vector<Mask>& coverage, Mask apex)
        : faces(f), covered(coverage), boundary(apex == 0) {
        contact_size = boundary ? 2 : 3;
        for (Mask face : faces) if (!(face & apex)) cells.push_back(face | apex);
        adj.resize(cells.size());
        caps.resize(cells.size());
        for (unsigned j=0;j<faces.size();++j) {
            int count=0;
            for (unsigned i=0;i<cells.size();++i) if ((cells[i] & faces[j]) == faces[j]) {
                caps[i].push_back(j);
                ++count;
            }
            require(count == 1);
        }
        for (unsigned i=0;i<cells.size();++i)
            for (unsigned j=0;j<cells.size();++j)
                if (std::popcount(cells[i]&cells[j]) == contact_size) adj[i] |= bit(j);
        first = std::min_element(adj.begin(),adj.end(),[](Mask a, Mask b) {
            return std::popcount(a) < std::popcount(b);
        }) - adj.begin();
        order.push_back(first);
    }

    void accept() {
        Mask seen=0;
        for (unsigned j=0;j<order.size();++j) {
            int i=order[j], prev=order[(j+order.size()-1)%order.size()], next=order[(j+1)%order.size()];
            require(!(seen & bit(i)) && (adj[i] & bit(prev)) && (adj[i] & bit(next)));
            seen |= bit(i);
            for (int k : caps[i]) {
                Mask f=faces[k], a=f&cells[prev], b=f&cells[next];
                require(a!=b && std::popcount(a)==2 && std::popcount(b)==2);
                Mask pair=a&b; // common corner names the pair of sides unambiguously
                if (boundary) covered[k] |= pair;
                else covered[k] |= f ^ pair;
            }
        }
        require(seen == bit(cells.size())-1);
        complete = covered == faces;
    }

    void extend(int last, Mask left) {
        if (!left) {
            if ((adj[last]&bit(first)) && order[1]<last) accept();
            return;
        }
        Mask live=left|bit(first)|bit(last);
        for (Mask s=left;s;s&=s-1)
            if (std::popcount(adj[std::countr_zero(s)]&live)<2) return;
        for (Mask s=adj[last]&left;s && !complete;s&=s-1) {
            int v=std::countr_zero(s);
            order.push_back(v);
            extend(v,left^bit(v));
            order.pop_back();
        }
    }

    void run() { extend(first, (bit(cells.size())-1)^bit(first)); }
};

int main() {
    int n, count=0, residual=0, need_internal=0;
    long long marked=0;
    std::string code;
    while (std::cin>>n>>code) {
        require(n>=4 && n<=26);
        std::istringstream input(code);
        std::string row;
        std::set<Mask> unique;
        int v=0;
        while (std::getline(input,row,',')) {
            require(row.size()>=3 && v<n);
            for (unsigned j=0;j<row.size();++j) {
                int a=row[j]-'a', b=row[(j+1)%row.size()]-'a';
                require(a>=0 && a<n && b>=0 && b<n && a!=b && a!=v && b!=v);
                unique.insert(bit(v)|bit(a)|bit(b));
            }
            ++v;
        }
        require(v==n && unique.size()==unsigned(2*n-4));
        std::vector<Mask> faces(unique.begin(),unique.end()), covered(faces.size());
        Search outer(faces,covered,0);
        outer.run();
        if (covered!=faces) ++need_internal;
        for (int apex=0;apex<n && covered!=faces;++apex) {
            Search inner(faces,covered,bit(apex));
            inner.run();
        }
        ++count;
        marked += faces.size();
        if (covered!=faces) {
            ++residual;
            std::cout << "residual " << count << ' ' << n << ' ' << code << '\n';
        }
    }
    require(std::cin.eof() && count);
    std::cout << "types " << count << " caps " << marked << " required internal " << need_internal
              << " residual " << residual << '\n';
}
