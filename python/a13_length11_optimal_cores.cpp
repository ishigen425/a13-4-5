// Complete a fixed 13-triple link to a 35-quad packing on 11 points.
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr unsigned points = 10;
constexpr unsigned slots = 128;
using Pool = std::bitset<slots>;

struct Core {
    std::vector<unsigned> words, chosen;
    std::array<Pool, slots> compatible;
    std::array<Pool, points> at_point;
    std::array<int, points> degree{}, upper{};
    std::uint64_t nodes = 0, completions = 0;

    void run(const std::array<unsigned, 13>& link) {
        upper.fill(13);
        for (unsigned triple : link)
            for (unsigned p = 0; p < points; ++p)
                if (triple >> p & 1) --upper[p];
        for (unsigned quad = 0; quad < (1u << points); ++quad) {
            if (__builtin_popcount(quad) != 4) continue;
            bool allowed = true;
            for (unsigned triple : link)
                if ((quad & triple) == triple) allowed = false;
            if (allowed) words.push_back(quad);
        }
        Pool all;
        for (unsigned j = 0; j < words.size(); ++j) {
            all.set(j);
            for (unsigned i = 0; i < words.size(); ++i)
                if (__builtin_popcount(words[i] & words[j]) <= 2) compatible[j].set(i);
            for (unsigned p = 0; p < points; ++p)
                if (words[j] >> p & 1) at_point[p].set(j);
        }
        search(all, 22);
        std::cerr << "nodes " << nodes << " completions " << completions << '\n';
    }

    void search(Pool active, int left) {
        ++nodes;
        if (left == 0) {
            ++completions;
            for (unsigned w : chosen) std::cout << w << ' ';
            std::cout << '\n';
            return;
        }
        if (active.count() < static_cast<unsigned>(left)) return;
        if (left <= 7) {
            for (unsigned p = 0; p < points; ++p) {
                const int need = upper[p] - 3 - degree[p];
                if (need > left || (need > 0 && (active & at_point[p]).count() < static_cast<unsigned>(need)))
                    return;
            }
        }
        std::array<unsigned, slots> order{};
        std::array<int, slots> bound{};
        std::size_t size = 0;
        int colors = 0;
        // An independent color class of the compatibility graph can contribute one quad.
        for (Pool remaining = active; remaining.any();) {
            ++colors;
            for (Pool group = remaining; group.any();) {
                const auto candidate = group._Find_first();
                order[size] = candidate;
                bound[size++] = colors;
                remaining.reset(candidate);
                group &= remaining & ~compatible[candidate];
            }
        }
        for (int j = static_cast<int>(size) - 1; j >= 0 && bound[j] >= left; --j) {
            const unsigned candidate = order[j];
            active.reset(candidate);
            const unsigned word = words[candidate];
            Pool pool = active & compatible[candidate];
            for (unsigned p = 0; p < points; ++p)
                if ((word >> p & 1) && ++degree[p] == upper[p]) pool &= ~at_point[p];
            chosen.push_back(word);
            search(pool, left - 1);
            chosen.pop_back();
            for (unsigned p = 0; p < points; ++p)
                if (word >> p & 1) --degree[p];
        }
    }
};

int main() {
    std::array<unsigned, 13> link;
    while (std::cin >> link[0]) {
        for (unsigned i = 1; i < link.size(); ++i)
            if (!(std::cin >> link[i])) return 2;
        for (unsigned i = 0; i < link.size(); ++i) {
            if (link[i] >= (1u << points) || __builtin_popcount(link[i]) != 3) return 2;
            for (unsigned j = 0; j < i; ++j)
                if (__builtin_popcount(link[i] & link[j]) > 1) return 2;
        }
        std::cout << "root";
        for (unsigned t : link) std::cout << ' ' << t;
        std::cout << '\n';
        Core().run(link);
    }
}
