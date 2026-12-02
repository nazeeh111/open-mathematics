// Standalone exact check of the signed edge functional.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int identity = 65;
constexpr int order = 15360;
constexpr int field[4][4] = {{0,0,0,0}, {0,1,2,3}, {0,2,3,1}, {0,3,1,2}};
using Triple = std::array<int, 3>;
struct Element { int translation; int matrix; };
struct Vertex {
    Element element;
    Triple step = {};
    Triple label = {};
    int parent;
    int incoming;
};

int product[256][256];
int ids[256][256];
Triple pair_label[256][256];
std::vector<Vertex> vertices;
std::array<Triple, order> norm, counts;
std::array<int, order> potential;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

int determinant(int matrix) {
    return field[matrix & 3][matrix >> 6] ^
           field[(matrix >> 2) & 3][(matrix >> 4) & 3];
}

Element multiply(Element g, Element h) {
    return {g.translation ^ product[g.matrix][h.translation],
            product[g.matrix][h.matrix]};
}

int index(Element g) {
    return ids[g.translation][g.matrix];
}

void graph() {
    for (int a = 0; a < 256; ++a) {
        for (int b = 0; b < 256; ++b) {
            int value = 0;
            for (int i = 0; i < 2; ++i) {
                for (int j = 0; j < 2; ++j) {
                    int first = field[(a >> (4*i)) & 3][(b >> (2*j)) & 3];
                    int second = field[(a >> (4*i+2)) & 3][(b >> (4+2*j)) & 3];
                    value |= (first ^ second) << (4*i+2*j);
                }
            }
            product[a][b] = value;
            ids[a][b] = -1;
        }
    }
    vertices.reserve(order);
    const std::array<Element, 3> generators = {{{identity, identity}, {0,45}, {0,47}}};
    vertices.push_back({{0,identity}, {}, {}, -1, -1});
    ids[0][identity] = 0;
    for (std::size_t i = 0; i < vertices.size(); ++i) {
        for (int kind = 0; kind < 3; ++kind) {
            Element next = multiply(vertices[i].element, generators[kind]);
            int& j = ids[next.translation][next.matrix];
            if (j < 0) {
                j = static_cast<int>(vertices.size());
                vertices.push_back({next, {}, {}, static_cast<int>(i), kind});
            }
            vertices[i].step[kind] = j;
        }
    }
    require(vertices.size() == order, "unexpected affine group size");
}

void load_labels(const char* filename) {
    std::ifstream input(filename);
    std::string linear, pairs, extra;
    require(bool(input >> linear >> pairs) && !(input >> extra), "invalid label file");
    require(linear.size() == 3 * order && pairs.size() == 1800, "invalid label count");
    for (int i = 0; i < order; ++i) {
        for (int k = 0; k < 3; ++k) {
            int value = linear[3*i+k] - '0';
            require(0 <= value && value < 4, "invalid linear label");
            vertices[i].label[k] = value;
        }
    }

    std::set<std::vector<int>> planes;
    for (int a = 0; a < 4; ++a) {
        for (int b = 0; b < 4; ++b) {
            if (a == 0 && b == 0) continue;
            int vector = a | (b << 4);
            std::vector<int> kernel;
            std::set<int> image;
            for (int v = 0; v < 256; ++v) {
                if (!product[v][vector]) kernel.push_back(v);
                image.insert(product[vector][v]);
            }
            planes.insert(kernel);
            planes.insert(std::vector<int>(image.begin(), image.end()));
        }
    }
    require(planes.size() == 10, "unexpected plane count");
    std::size_t i = 0;
    for (const auto& plane : planes) {
        require(plane.size() == 16, "unexpected plane size");
        for (int h = 0; h < 256; ++h) {
            if (determinant(h) != 1) continue;
            for (int kind = 0; kind < 3; ++kind) {
                int value = pairs[i++] - '0';
                require(value == 0 || value == 1, "invalid pair label");
                for (int t : plane) pair_label[t][h][kind] ^= value;
            }
        }
    }
    require(i == pairs.size(), "unexpected plane label count");
}

// Each cost is on a positive Cayley step. An a/d step becomes the
// difference of the two spokes in its order-three/order-five star.
int cayley_cost(int vertex, int kind) {
    int next = vertices[vertex].step[kind];
    return norm[vertex][kind] - (kind ? norm[next][kind] : 0);
}

void verify_norm(Element q, Element square, bool long_case) {
    for (int i = 0; i < order; ++i) {
        int q1 = index(multiply(q, vertices[i].element));
        int q2 = index(multiply(q, vertices[q1].element));
        int q3 = index(multiply(q, vertices[q2].element));
        int h = vertices[i].element.matrix;
        int h1 = vertices[q1].element.matrix;
        for (int k = 0; k < 3; ++k) {
            int value = vertices[i].label[k] + vertices[q1].label[k];
            if (long_case) {
                value += vertices[q2].label[k] + vertices[q3].label[k];
                value += 2*(pair_label[square.translation][h][k] +
                            pair_label[square.translation][h1][k]);
            } else {
                value *= 2;
            }
            norm[i][k] = value % 4;
        }
    }
    potential[0] = 0;
    for (int i = 1; i < order; ++i) {
        int parent = vertices[i].parent;
        int kind = vertices[i].incoming;
        potential[i] = (potential[parent] + cayley_cost(parent, kind) + 4) % 4;
    }
    for (int i = 0; i < order; ++i) {
        for (int k = 0; k < 3; ++k) {
            int next = vertices[i].step[k];
            require((potential[i] + cayley_cost(i,k) + 4) % 4 == potential[next],
                    "norm cochain is nonzero on a cycle");
        }
    }
}

void verify_base(int q, Element square, bool long_case) {
    std::vector<int> word;
    for (int i = q; i != 0; i = vertices[i].parent) word.push_back(vertices[i].incoming);
    std::reverse(word.begin(), word.end());
    int i = 0;
    for (int repetition = 0; repetition < 4; ++repetition) {
        for (int kind : word) {
            int j = vertices[i].step[kind];
            ++counts[i][kind];
            if (kind) --counts[j][kind];
            i = j;
        }
    }
    require(i == 0, "bare fourth power did not close");
    int voltage = 0;
    Triple weights[256] = {};
    for (int v = 0; v < order; ++v) {
        for (int kind = 0; kind < 3; ++kind) {
            int count = counts[v][kind];
            counts[v][kind] = 0;
            voltage += vertices[v].label[kind] * count;
            weights[vertices[v].element.matrix][kind] += count % 2 != 0;
        }
    }
    for (int h = 0; h < 256; ++h) {
        for (int kind = 0; kind < 3; ++kind) {
            require(weights[h][kind] % 2 == 0, "unexpected unpaired edge parity");
            if (long_case) voltage += pair_label[square.translation][h][kind]*weights[h][kind];
            else require(weights[h][kind] == 0, "short fourth-power chain is not even");
        }
    }
    require(voltage % 4 == 0, "nonzero bare fourth-power value");
}
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "usage: verify labels.txt");
        graph();
        load_labels(argv[1]);
        int longs = 0, shorts = 0, good = 0;
        for (int i = 0; i < order; ++i) {
            Element q = vertices[i].element;
            Element square = multiply(q,q);
            if (index(multiply(square,square)) != 0) continue;
            if (q.matrix == identity && determinant(q.translation)) {
                ++good;
                continue;
            }
            bool long_case = index(square) != 0;
            if (long_case) {
                require(square.matrix == identity && determinant(square.translation) == 0,
                        "wrong order-four square type");
                ++longs;
            } else {
                ++shorts;
            }
            verify_norm(q,square,long_case);
            verify_base(i,square,long_case);
        }
        require(longs == 3600 && shorts == 316 && good == 180, "unexpected case counts");
        int x = vertices[0].step[0];
        require(vertices[x].step[0] == 0, "target square downstairs");
        int target = 2*(vertices[0].label[0] + vertices[x].label[0]) % 4;
        require(target == 2, "target value must be 2");
        std::cout << longs << " order-four images and " << shorts
                  << " short bad images verified, including every kernel twist.\n"
                  << "Target x^8 has value " << target << " modulo four.\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
