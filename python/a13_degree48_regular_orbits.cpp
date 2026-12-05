#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

constexpr int n = 12;
using Leave = std::array<unsigned short, 28>;
using Action = std::array<unsigned short, 220>;

struct Hash {
    std::size_t operator()(const Leave& leave) const {
        std::size_t result = 0xcbf29ce484222325ULL;
        for (auto t : leave) result = (result ^ t) * 0x100000001b3ULL;
        return result;
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const int shape = std::stoi(argv[1]);
    std::vector<std::vector<int>> row;
    if (shape == 1) row = {{1,2,3,4,5,6,7}};
    if (shape == 2) row = {{1,2,3},{4,5,6,7}};
    if (shape == 3) row = {{1,2,3},{1,4,5,6}};
    if (shape == 4) row = {{1,2,3},{1,4,2,5}};
    if (row.empty()) return 2;
    std::array<int,n> neighbors{};
    for (const auto& cycle : row)
        for (unsigned i = 0; i < cycle.size(); ++i) {
            const int a = cycle[i], b = cycle[(i+1)%cycle.size()];
            neighbors[a] |= 1 << b;
            neighbors[b] |= 1 << a;
        }

    const unsigned limit = 1 << n;
    std::array<int, limit> index{};
    std::vector<unsigned> mask;
    for (unsigned t=0; t<limit; ++t)
        if (std::popcount(t) == 3) {
            index[t] = mask.size();
            mask.push_back(t);
        }
    std::array<std::vector<int>,3> classes;
    for (int v=1; v<n; ++v) classes[std::popcount((unsigned)neighbors[v])/2].push_back(v);
    const auto source = classes;
    std::vector<Action> actions;
    do {
        do {
            do {
                std::array<int,n> p{};
                for (unsigned c=0; c<classes.size(); ++c)
                    for (unsigned i=0; i<classes[c].size(); ++i) p[source[c][i]] = classes[c][i];
                auto image = [&](unsigned t) {
                    unsigned result = 0;
                    for (;t;t&=t-1) result |= 1 << p[std::countr_zero(t)];
                    return result;
                };
                bool ok = true;
                for (int v=1; v<n; ++v)
                    if (image(neighbors[v]) != static_cast<unsigned>(neighbors[p[v]])) ok = false;
                if (!ok) continue;
                Action f;
                for (unsigned i=0; i<mask.size(); ++i) f[i] = index[image(mask[i])];
                actions.push_back(f);
            } while (std::next_permutation(classes[2].begin(),classes[2].end()));
        } while (std::next_permutation(classes[1].begin(),classes[1].end()));
    } while (std::next_permutation(classes[0].begin(),classes[0].end()));

    std::ifstream input(argv[2]);
    std::ofstream output(argv[3]);
    if (!input || !output) return 2;
    std::unordered_set<Leave,Hash> leaves;
    unsigned first;
    unsigned lines = 0;
    while (input >> first) {
        Leave f;
        if (first >= limit || std::popcount(first)!=3) return 2;
        f[0] = index[first];
        for (unsigned i=1; i<f.size(); ++i) {
            unsigned t;
            if (!(input >> t) || t >= limit || std::popcount(t)!=3) return 2;
            f[i] = index[t];
        }
        std::sort(f.begin(),f.end());
        leaves.insert(f);
        ++lines;
    }

    const auto distinct = leaves.size();
    std::vector<Leave> representatives;
    while (!leaves.empty()) {
        Leave seed = *leaves.begin(), minimum = seed;
        for (const auto& action : actions) {
            Leave image;
            for (unsigned i=0;i<seed.size();++i) image[i] = action[seed[i]];
            std::sort(image.begin(), image.end());
            minimum = std::min(minimum,image);
            leaves.erase(image);
        }
        representatives.push_back(minimum);
    }
    std::sort(representatives.begin(), representatives.end());
    for (const Leave& seed : representatives) {
        for (unsigned t : seed) output << mask[t] << ' ';
        output << '\n';
    }
    std::cout << "shape " << shape << " aut " << actions.size() << " raw " << lines
              << " distinct " << distinct << " rooted " << representatives.size() << '\n';
}
