// Canonicalize 28-triangle leaves by incidence refinement and individualization.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

constexpr int N = 12;
using Leave = std::array<unsigned short, 28>;
using Color = std::array<unsigned char, N>;

struct Hash {
    std::size_t operator()(const Leave& leave) const {
        std::size_t result = 0xcbf29ce484222325ULL;
        for (auto t : leave) result = (result ^ t) * 0x100000001b3ULL;
        return result;
    }
};

struct Certificate {
    Leave leave;
    std::array<std::vector<std::pair<unsigned char, unsigned char>>, N> incident;

    explicit Certificate(const Leave& input): leave(input) {
        for (unsigned t : leave) {
            const int a = std::countr_zero(t); t &= t - 1;
            const int b = std::countr_zero(t); t &= t - 1;
            const int c = std::countr_zero(t);
            incident[a].emplace_back(b, c);
            incident[b].emplace_back(a, c);
            incident[c].emplace_back(a, b);
        }
    }

    Color refine(Color colors) const {
        std::array<int, N> order;
        std::iota(order.begin(), order.end(), 0);
        for (;;) {
            std::array<std::array<unsigned char, 17>, N> signatures{};
            for (int v = 0; v < N; ++v) {
                auto& key = signatures[v];
                key[0] = colors[v];
                auto entry = key.begin() + 1;
                for (auto [i, j] : incident[v])
                    *entry++ = 1 + 16 * std::min(colors[i], colors[j]) + std::max(colors[i], colors[j]);
                std::sort(key.begin() + 1, entry);
            }
            std::sort(order.begin(), order.end(), [&](int i, int j) { return signatures[i] < signatures[j]; });
            Color next{};
            for (int i = 1; i < N; ++i)
                next[order[i]] = next[order[i-1]] + (signatures[order[i]] != signatures[order[i-1]]);
            if (next == colors) return next;
            colors = next;
        }
    }

    Leave canonical(Color colors = {}) const {
        colors = refine(colors);
        const auto classes = 1 + *std::max_element(colors.begin(), colors.end());
        if (classes == N) {
            Leave image;
            for (unsigned i = 0; i < leave.size(); ++i) {
                unsigned moved = 0;
                for (unsigned t = leave[i]; t; t &= t - 1) moved |= 1u << colors[std::countr_zero(t)];
                image[i] = moved;
            }
            std::sort(image.begin(), image.end());
            return image;
        }
        std::array<int, N> count{};
        for (auto color : colors) ++count[color];
        int choice = -1;
        for (int c = 0; c < classes; ++c)
            if (count[c] > 1 && (choice < 0 || count[c] < count[choice])) choice = c;
        Leave best;
        best.fill(1 << N);
        for (int v = 0; v < N; ++v) if (colors[v] == choice) {
            Color child = colors;
            child[v] = classes;
            best = std::min(best, canonical(child));
        }
        return best;
    }
};

#ifndef A13_LEAVE_NORMALIZE_LIBRARY
int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const std::string profile = argv[1];
    if (profile.size() >= N) return 2;
    int deficit = 0;
    char previous = '4';
    for (char digit : profile) {
        if (digit < '1' || digit > previous) return 2;
        deficit += digit - '0';
        previous = digit;
    }
    if (deficit != 12) return 2;
    std::array<int, N> expected{};
    expected.fill(4);
    for (unsigned i = 0; i < profile.size(); ++i) expected[N-1-i] = 4 + 3 * (profile[i] - '0');
    std::ifstream in(argv[2]);
    std::ofstream out(argv[3]);
    if (!in || !out) return 2;
    std::unordered_set<Leave, Hash> unique;
    uint64_t rows = 0;
    unsigned first;
    while (in >> first) {
        Leave leave;
        std::array<int, N> degree{};
        std::bitset<1 << N> seen, odd;
        for (unsigned i = 0; i < leave.size(); ++i) {
            unsigned t = first;
            if (i && !(in >> t)) return 2;
            if (t >= (1 << N) || std::popcount(t) != 3 || seen.test(t)) return 2;
            leave[i] = t;
            const unsigned a = t & -t;
            const unsigned b = (t ^ a) & -(t ^ a);
            const unsigned c = t ^ a ^ b;
            for (unsigned rest = ((1 << N) - 1) ^ t; rest; rest &= rest - 1) {
                const unsigned d = rest & -rest;
                if (seen.test(a | b | d) && seen.test(a | c | d) && seen.test(b | c | d)) return 2;
            }
            seen.set(t);
            for (unsigned bits = t; bits; bits &= bits - 1) {
                ++degree[std::countr_zero(bits)];
                odd.flip(t ^ (bits & -bits));
            }
        }
        std::sort(degree.begin(), degree.end());
        if (degree != expected || odd.any()) return 2;
        unique.insert(Certificate(leave).canonical());
        ++rows;
    }
    if (!in.eof()) return 2;
    std::vector<Leave> ordered(unique.begin(), unique.end());
    std::sort(ordered.begin(), ordered.end());
    for (unsigned i = 0; i < ordered.size(); ++i) {
        out << profile << '-' << i;
        for (unsigned t : ordered[i]) out << ' ' << t;
        out << '\n';
    }
    std::cout << profile << " raw " << rows << " normalized " << ordered.size() << '\n';
}
#endif
