// Three check equations. Enumerate columns in PG(2,5) after fixing a basis.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Point = std::array<int,3>;
constexpr int size = 31;
std::vector<Point> points{{1,0,0},{0,1,0},{0,0,1}};
int dot[size][size], chosen[10], weights[10], cap[10], power[10];
int length, total, direct, merged;

bool coefficient(int i, int degree, int supply) {
    if (degree == 12) {
        int sum = 0;
        for (int y=0; y<size; ++y) {
            int t = 1;
            for (int j=0; j<i && t; ++j)
                for (int k=0; k<power[j]; ++k)
                    t = t*dot[chosen[j]][y]%5;
            sum += t;
        }
        return sum%5 != 0;
    }
    if (i == length || degree+supply < 12) return false;
    for (int j=std::min(cap[i],12-degree); j>=0; --j) {
        power[i] = j;
        if (coefficient(i+1,degree+j,supply-cap[i])) return true;
    }
    return false;
}

void test() {
    ++total;
    int supply = 0;
    for (int i=0; i<length; ++i) {
        cap[i] = 4-weights[i];
        supply += cap[i];
    }
    if (coefficient(0,0,supply)) {
        ++direct;
        return;
    }
    for (int i=0; i<length; ++i) if (weights[i]>=3) {
        cap[i] += 2;
        bool ok = coefficient(0,0,supply+2);
        cap[i] -= 2;
        if (ok) {
            ++merged;
            return;
        }
    }
    throw std::logic_error("no certificate for this list");
}

bool allowed(int x, int i) {
    if (std::find(chosen,chosen+i,x) != chosen+i) return false;
    // Weights arrive in increasing order. Check the lightest three
    // and four on every line that changes when x is added.
    for (int y=0; y<size; ++y) if (!dot[x][y]) {
        int n = 0, s = 0;
        for (int j=0; j<=i && n<4; ++j) if (!dot[chosen[j]][y]) {
            s += weights[j];
            if (++n == 3 && s<8) return false;
            if (n == 4 && s<12) return false;
        }
    }
    return true;
}

void visit(int i) {
    if (i == length) {
        test();
        return;
    }
    int start = i>3 && weights[i] == weights[i-1] ? chosen[i-1]+1 : 3;
    for (int x=start; x<size; ++x) {
        chosen[i] = x;
        if (allowed(x,i)) visit(i+1);
    }
}

void run(const std::string& pattern, int count, int plain) {
    length = int(pattern.size());
    for (int i=0; i<length; ++i) weights[i] = pattern[i]-'0';
    total = direct = merged = 0;
    for (int i=0; i<3; ++i) chosen[i] = i;
    visit(3);
    std::cout << pattern << ' ' << total << ' ' << direct << ' ' << merged << '\n';
    if (total!=count || direct!=plain || merged!=count-plain)
        throw std::logic_error("unexpected search count");
}
}

int main() {
    for (int a=1; a<125; ++a) {
        Point p{a%5,a/5%5,a/25};
        if (*std::find_if(p.begin(),p.end(),[](int v){return v!=0;})==1 &&
            std::find(points.begin(),points.end(),p)==points.end()) points.push_back(p);
    }
    if (points.size()!=size) throw std::logic_error("projective representatives");
    for (int i=0; i<size; ++i)
        for (int j=0; j<size; ++j) {
            for (int k=0; k<3; ++k) dot[i][j] += points[i][k]*points[j][k];
            dot[i][j] %= 5;
        }
    run("222333333",784,672);
    run("2223333333",112,112);
    run("222333334",34224,0);
    run("223333333",26040,0);
}
