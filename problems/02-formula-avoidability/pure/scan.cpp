// Reuse the finite witness search and binary encoding helpers.
#define main coding_screen_main
#include "../candidates/screen.cpp"
#undef main
std::string instantiate(const std::string& pattern, const std::array<std::string, 4>& images) {
    std::string fragment;
    for (const char variable : pattern) {
        fragment += images.at(variable - 'A');
    }
    return fragment;
}

void verify(const std::string& word, const std::array<std::string, 4>& images) {
    for (const auto& image : images) {
        if (image.empty()) {
            throw std::logic_error("Erasing witness");
        }
    }
    if (word.find(instantiate("ABCDADC", images)) == std::string::npos
        || word.find(instantiate("CDADCBA", images)) == std::string::npos) {
        throw std::logic_error("Invalid occurrence witness");
    }
}

int main() {
    std::cout << "len0 len1 morphisms unit short medium survivors\n";
    for (int len0 = 2; len0 <= 10; ++len0) {
        for (int len1 = 1; len1 <= 10; ++len1) {
            std::array<unsigned, 4> stages{};
            for (int x = 0; x < (1 << (len0 - 1)); ++x) {
                for (int y = 0; y < (1 << len1); ++y) {
                    const Morphism morphism{binary_code(x, len0), binary_code(y, len1)};
                    const auto initial = fixed_prefix(morphism, 64);
                    const auto mask = unit_mask(initial);
                    const auto shared = mask & (mask >> 16);
                    if (shared) {
                        int bits = 0;
                        while ((shared & (1U << bits)) == 0) {
                            ++bits;
                        }
                        const auto unit = binary_code(bits, 4);
                        verify(initial, {unit.substr(0, 1), unit.substr(1, 1),
                                         unit.substr(2, 1), unit.substr(3, 1)});
                        ++stages[0];
                        continue;
                    }
                    const auto short_witness = find_occurrence(initial, 2);
                    if (short_witness.first >= 0) {
                        verify(initial, short_witness.substitution);
                        ++stages[1];
                        continue;
                    }
                    const auto medium = fixed_prefix(morphism, 384);
                    const auto medium_witness = find_occurrence(medium, 6);
                    if (medium_witness.first >= 0) {
                        verify(medium, medium_witness.substitution);
                        ++stages[2];
                        continue;
                    }
                    ++stages[3];
                    std::cerr << "survivor " << morphism[0] << ' ' << morphism[1] << '\n';
                }
            }
            std::cout << len0 << ' ' << len1 << ' ' << (1U << (len0 + len1 - 1));
            for (const auto count : stages) {
                std::cout << ' ' << count;
            }
            std::cout << std::endl;
        }
    }
}
