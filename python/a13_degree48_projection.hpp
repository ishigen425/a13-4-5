#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace a13_projection {

constexpr unsigned labels = 12;
constexpr unsigned feature_count = 2 * 5 * 5 * 9;
using Neighbors = std::array<uint16_t, labels>;
using NeighborRows = std::array<Neighbors, labels>;

struct Triangles {
    std::array<uint16_t, 17> masks{};
    unsigned size = 0;

    void add(unsigned mask) {
        if (size == masks.size()) throw std::runtime_error("point degree exceeds seventeen");
        masks[size++] = mask;
    }
};

struct ArmProjection {
    NeighborRows neighbors{};
    std::array<Triangles, labels> through{};

    void add(unsigned quad) {
        for (unsigned bits = quad; bits; bits &= bits - 1) {
            const unsigned x = std::countr_zero(bits);
            through[x].add(quad ^ (1u << x));
            for (unsigned rest = bits & (bits - 1); rest; rest &= rest - 1) {
                const unsigned y = std::countr_zero(rest);
                const unsigned other = quad ^ (1u << x) ^ (1u << y);
                if (neighbors[x][y] & other) throw std::runtime_error("repeated projected triple");
                neighbors[x][y] |= other;
                neighbors[y][x] |= other;
            }
        }
    }
};

class Catalogue {
    std::array<uint64_t, feature_count> vertex_weight;
    std::vector<uint64_t> edge_weight;
    std::unordered_map<uint64_t, unsigned char> classes;

    static uint64_t mix(uint64_t value) {
        value = (value ^ (value >> 30)) * 0xbf58476d1ce4e5b9ULL;
        value = (value ^ (value >> 27)) * 0x94d049bb133111ebULL;
        return value ^ (value >> 31);
    }

    // A relabeling preserves the vertex colors, weighted edge incidences,
    // and the multisets of the two types of colored triangle. Hash collisions
    // can allow an extra projection, but cannot remove a valid projection.
    uint64_t fingerprint(const ArmProjection& a, unsigned point_a,
                         const ArmProjection& b, unsigned point_b,
                         const Neighbors& matching, unsigned ignored) const {
        uint64_t result = 0;
        Neighbors from_a{}, from_b{};
        std::array<unsigned, labels> color{};
        std::array<uint64_t, labels> neighborhood{};
        const unsigned kept = ((1u << labels) - 1) & ~ignored;
        for (unsigned bits = kept; bits; bits &= bits - 1) {
            const unsigned x = std::countr_zero(bits);
            const unsigned available = kept & ~matching[x];
            from_a[x] = a.neighbors[point_a][x] & available;
            from_b[x] = b.neighbors[point_b][x] & available;
            const unsigned in_a = std::popcount(from_a[x]) / 2;
            const unsigned in_b = std::popcount(from_b[x]) / 2;
            const unsigned shared = std::popcount(static_cast<unsigned>(from_a[x] & from_b[x]));
            color[x] = (((matching[x] != 0) * 5 + in_a) * 5 + in_b) * 9 + shared;
            neighborhood[x] = vertex_weight[color[x]];
            result += neighborhood[x];
        }
        for (unsigned bits = kept; bits; bits &= bits - 1) {
            const unsigned x = std::countr_zero(bits);
            const unsigned higher = bits & (bits - 1);
            for (unsigned edges = (from_a[x] | from_b[x] | matching[x]) & higher; edges; edges &= edges - 1) {
                const unsigned y = std::countr_zero(edges);
                const unsigned low = std::min(color[x], color[y]);
                const unsigned high = std::max(color[x], color[y]);
                const unsigned state = (matching[x] >> y & 1) ? 4 :
                    (from_a[x] >> y & 1) + 2 * (from_b[x] >> y & 1);
                const uint64_t weight = edge_weight[(low * feature_count + high) * 5 + state];
                result += weight;
                neighborhood[x] += weight;
                neighborhood[y] += weight;
            }
        }
        for (unsigned bits = kept; bits; bits &= bits - 1)
            result += mix(neighborhood[std::countr_zero(bits)]);
        const auto add_triangles = [&](const Triangles& triangles, const Neighbors& opposite, uint64_t side) {
            for (unsigned i = 0; i < triangles.size; ++i) {
                unsigned bits = triangles.masks[i];
                if (bits & ignored) continue;
                std::array<unsigned, 3> points;
                for (auto& p : points) {
                    p = std::countr_zero(bits);
                    bits &= bits - 1;
                }
                std::array<uint64_t, 3> traits;
                for (unsigned j = 0; j < 3; ++j) {
                    const unsigned x = points[(j + 1) % 3], y = points[(j + 2) % 3];
                    traits[j] = neighborhood[points[j]] ^ ((opposite[x] >> y & 1) * side);
                }
                std::sort(traits.begin(), traits.end());
                result += mix(traits[0] ^ std::rotl(traits[1], 13) ^ std::rotl(traits[2], 31) ^ side);
            }
        };
        add_triangles(a.through[point_a], from_b, 0x243f6a8885a308d3ULL);
        add_triangles(b.through[point_b], from_a, 0x13198a2e03707344ULL);
        return result;
    }

public:
    Catalogue() : edge_weight(feature_count * feature_count * 5) {
        std::mt19937_64 random(5817989);
        for (auto& value : vertex_weight) value = random();
        for (auto& value : edge_weight) value = random();
        classes.reserve(1500000);
    }

    void load(const char* path, unsigned char category, unsigned expected_rows) {
        std::ifstream input(path);
        if (!input) throw std::runtime_error("cannot open projection catalogue");
        unsigned rows = 0;
        for (std::string line; std::getline(input, line);) {
            std::istringstream read(line);
            ArmProjection link;
            unsigned blocks = 0;
            for (unsigned quad; read >> quad;) {
                if (quad >= (1u << labels) || std::popcount(quad) != 4)
                    throw std::runtime_error("invalid projection catalogue mask");
                link.add(quad);
                ++blocks;
            }
            const auto high = std::count_if(link.through.begin(), link.through.end(),
                                            [](const Triangles& t) { return t.size == 17; });
            if (blocks != 48 || (1u << std::min<std::ptrdiff_t>(high, 2)) != category)
                throw std::runtime_error("wrong degree-48 catalogue category");

            for (unsigned p = 0; p < labels; ++p) for (unsigned q = p + 1; q < labels; ++q) {
                if (std::popcount(link.neighbors[p][q]) < 8) continue;
                const unsigned ignored = (1u << p) | (1u << q);
                Neighbors matching{};
                for (unsigned i = 0; i < link.through[p].size; ++i) {
                    const unsigned t = link.through[p].masks[i];
                    if (!(t >> q & 1)) continue;
                    const unsigned pair = t ^ (1u << q);
                    const unsigned x = std::countr_zero(pair);
                    const unsigned y = std::countr_zero(pair ^ (1u << x));
                    matching[x] = 1u << y;
                    matching[y] = 1u << x;
                }
                classes[fingerprint(link, p, link, q, matching, ignored)] |= category;
                classes[fingerprint(link, q, link, p, matching, ignored)] |= category;
            }
            ++rows;
        }
        if (rows != expected_rows) throw std::runtime_error("incomplete projection catalogue");
    }

    unsigned possible_classes(const ArmProjection& a, unsigned point_a,
                              const ArmProjection& b, unsigned point_b,
                              const Neighbors& matching, unsigned ignored) const {
        const auto fit = classes.find(fingerprint(a, point_a, b, point_b, matching, ignored));
        return fit == classes.end() ? 0 : fit->second;
    }

    std::size_t size() const { return classes.size(); }
};

} // namespace a13_projection
