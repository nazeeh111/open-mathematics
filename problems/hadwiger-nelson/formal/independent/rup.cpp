// Check the RUP fragment of text LRAT. No graph or solver code is shared.
// Only original clauses and successfully checked clauses can be reasons.
// Deletions are immaterial to validity, so the database is monotone.
#include <algorithm>
#include <climits>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Clause=vector<int>;
int lineNumber=0;
static void check(bool ok){
    if(!ok)throw runtime_error("invalid LRAT input at proof line "+to_string(lineNumber));
}
int main(int argc,char**argv) try {
    check(argc==3);
    ifstream input(argv[1]), proof(argv[2]);
    string p,cnf;int variables,clauses;
    check(bool(input>>p>>cnf>>variables>>clauses)&&p=="p"&&cnf=="cnf");
    check(variables>0&&variables<10000000&&clauses>0&&clauses<10000000);
    auto valid=[&](int x){check(x>=-variables&&x<=variables&&x);};
    vector<Clause> db(1);
    auto normalize=[](Clause& c){
        sort(c.begin(),c.end());
        c.erase(unique(c.begin(),c.end()),c.end());
    };
    for(int j=0;j<clauses;++j){
        Clause c;
        for(int x;;){check(bool(input>>x));if(!x)break;valid(x);c.push_back(x);}
        normalize(c);
        db.push_back(std::move(c));
    }
    check(!(input>>p) && input.eof());
    vector<int> marked(2*variables+1,0);
    auto holds=[&](int x){return marked[x+variables]==lineNumber;};
    auto mark=[&](int x){marked[x+variables]=lineNumber;};
    int additions=0;
    long long total=0;
    bool ended=false;
    for(string line;getline(proof,line);){
        check(lineNumber<INT_MAX);++lineNumber;
        istringstream row(line);
        int id;
        check(bool(row>>id)&&id>0);
        row>>ws;
        if(row.peek()=='d')continue;
        check(id==int(db.size()));
        Clause c;bool conflict=false;
        for(int x;;){
            check(bool(row>>x));if(!x)break;valid(x);
            if(holds(x))conflict=true;
            mark(-x);c.push_back(x);
        }
        for(int hint;;){
            check(bool(row>>hint));if(!hint)break;
            // Reject negative hints and any request to use future clauses.
            check(hint>0&&hint<id);
            if(conflict)continue;
            ++total;
            int unit=0;
            for(int x:db.at(hint)){
                if(holds(-x))continue;
                check(!unit);
                unit=x;
            }
            if(unit)mark(unit);else conflict=true;
        }
        check(conflict&&!(row>>p));
        normalize(c);
        ++additions;
        if(c.empty())ended=true;
        db.push_back(std::move(c));
    }
    check(ended && proof.eof());
    cout<<additions<<" "<<total<<'\n';
} catch(const exception& err){
    cerr<<err.what()<<'\n';
    return 1;
}
