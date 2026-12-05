// Exhaust the relative embeddings of two 50-block point links.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

constexpr int N = 11;
constexpr int MASKS = 1 << N;
constexpr int QUADS = 330;
constexpr int PENTADS = 462;
using Perm = std::array<int, N>;
using Quadset = std::bitset<QUADS>;
using Core = std::bitset<PENTADS>;

std::vector<int> quads, pentads;
std::array<int, MASKS> q_index;
std::array<Quadset, PENTADS> faces;
std::array<Core, PENTADS> adjacent;

void setup() {
    q_index.fill(-1);
    for (int mask = 0; mask < MASKS; ++mask) {
        int size = std::popcount(static_cast<unsigned>(mask));
        if (size == 4) {
            q_index[mask] = static_cast<int>(quads.size());
            quads.push_back(mask);
        } else if (size == 5) {
            pentads.push_back(mask);
        }
    }
    for (int i = 0; i < PENTADS; ++i) {
        int mask = pentads[i];
        for (int bits = mask; bits; bits &= bits - 1) {
            faces[i].set(q_index.at(mask ^ (bits & -bits)));
        }
        for (int j = 0; j < PENTADS; ++j) {
            if (std::popcount(static_cast<unsigned>(mask & pentads[j])) < 4) {
                adjacent[i].set(j);
            }
        }
    }
}

std::vector<int> order_key(const Quadset& set) {
    std::vector<int> result;
    for (size_t i = set._Find_first(); i < QUADS; i = set._Find_next(i)) {
        result.push_back(static_cast<int>(i));
    }
    return result;
}

int image(int mask, const Perm& perm) {
    int result = 0;
    for (unsigned bits = mask; bits; bits &= bits - 1) {
        result |= 1 << perm[std::countr_zero(bits)];
    }
    return result;
}

Quadset image(const Quadset& set, const Perm& perm) {
    Quadset result;
    for (size_t i = set._Find_first(); i < QUADS; i = set._Find_next(i)) {
        result.set(q_index.at(image(quads[i], perm)));
    }
    return result;
}

int compress(int mask, int pivot) {
    int low = (1 << pivot) - 1;
    return (mask & low) | ((mask >> 1) & ~low);
}

struct TripleSystem {
    std::vector<int> blocks;
    std::array<std::array<int, N>, N> third;
    std::array<std::vector<int>, N> signature;
    std::vector<std::vector<int>> key;

    explicit TripleSystem(std::vector<int> triples) : blocks(std::move(triples)) {
        std::array<int, N> degrees{};
        for (auto& row : third) {
            row.fill(-1);
        }
        for (unsigned mask : blocks) {
            for (unsigned bits = mask; bits; bits &= bits - 1) {
                int i = std::countr_zero(bits);
                ++degrees[i];
                auto rest = mask ^ (1U << i);
                int j = std::countr_zero(rest);
                int k = std::countr_zero(rest & (rest - 1));
                assert(third[j][k] < 0);
                third[j][k] = third[k][j] = i;
            }
        }
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (i == j) {
                    continue;
                }
                int k = third[i][j];
                signature[i].push_back(10 * degrees[j] + (k < 0 ? 0 : degrees[k]));
            }
            std::sort(signature[i].begin(), signature[i].end());
            signature[i].push_back(degrees[i]);
            key.push_back(signature[i]);
        }
        std::sort(key.begin(), key.end());
    }
};

struct Isomorphisms {
    const TripleSystem& first;
    const TripleSystem& second;
    std::vector<Perm> result;
    size_t limit;

    bool add(Perm& map, Perm& inverse, int i, int j) const {
        if (map[i] >= 0) {
            return map[i] == j;
        }
        if (inverse[j] >= 0 || first.signature[i] != second.signature[j]) {
            return false;
        }
        map[i] = j;
        inverse[j] = i;
        for (int a = 0; a < N; ++a) {
            if (a == i || map[a] < 0) {
                continue;
            }
            int u = first.third[i][a], v = second.third[j][map[a]];
            if ((u < 0) != (v < 0) || (u >= 0 && !add(map, inverse, u, v))) {
                return false;
            }
        }
        return true;
    }

    void visit(const Perm& map, const Perm& inverse) {
        int branch = -1;
        std::vector<int> choices;
        for (int i = 0; i < N; ++i) {
            if (map[i] >= 0) {
                continue;
            }
            std::vector<int> trial;
            for (int j = 0; j < N; ++j) {
                if (inverse[j] < 0 && first.signature[i] == second.signature[j]) {
                    trial.push_back(j);
                }
            }
            if (branch < 0 || trial.size() < choices.size()) {
                branch = i;
                choices = std::move(trial);
            }
        }
        if (branch < 0) {
            result.push_back(map);
            return;
        }
        for (int j : choices) {
            Perm forward = map, backward = inverse;
            if (add(forward, backward, branch, j)) {
                visit(forward, backward);
                if (result.size() >= limit) {
                    return;
                }
            }
        }
    }

    Isomorphisms(const TripleSystem& a, const TripleSystem& b, size_t cap)
        : first(a), second(b), limit(cap) {
        if (a.key == b.key) {
            Perm empty;
            empty.fill(-1);
            visit(empty, empty);
        }
    }
};

struct LinkClass {
    TripleSystem root;
    std::vector<Perm> aut;
    std::map<std::vector<int>, Quadset> arms;
    std::map<std::vector<int>, Quadset> other_arms;

    explicit LinkClass(const TripleSystem& system)
        : root(system), aut(Isomorphisms(root, root, 1000000).result) {
        assert(!aut.empty() && aut.size() < 1000000);
    }

    void add(const Quadset& raw, bool other) {
        Quadset best = raw;
        auto key = order_key(raw);
        for (const auto& perm : aut) {
            auto transformed = image(raw, perm);
            auto next_key = order_key(transformed);
            if (next_key < key) {
                key = std::move(next_key);
                best = transformed;
            }
        }
        auto& family = other ? other_arms : arms;
        family.emplace(std::move(key), best);
    }
};

struct Completion {
    uint64_t nodes = 0;
    std::vector<int> chosen;

    bool visit(Core pool, int needed) {
        ++nodes;
        if (needed == 0) {
            return true;
        }
        if (pool.count() < static_cast<size_t>(needed)) {
            return false;
        }
        std::array<int, PENTADS> order, bound;
        int size = 0, color = 0;
        Core active = pool;
        while (active.any()) {
            ++color;
            Core group = active;
            while (group.any()) {
                size_t i = group._Find_first();
                order[size] = static_cast<int>(i);
                bound[size++] = color;
                active.reset(i);
                group &= active & ~adjacent[i];
            }
        }
        for (int j = size - 1; j >= 0 && bound[j] >= needed; --j) {
            int i = order[j];
            chosen.push_back(pentads[i]);
            if (visit(pool & adjacent[i], needed - 1)) {
                return true;
            }
            chosen.pop_back();
            pool.reset(i);
        }
        return false;
    }
};

size_t load_links(std::vector<LinkClass>& classes, const char* filename, bool other, size_t degree) {
    std::ifstream input(filename);
    assert(input.good());
    size_t input_links = 0;
    for (std::string line; std::getline(input, line);) {
        std::istringstream stream(line);
        std::vector<int> blocks;
        for (int mask; stream >> mask;) {
            blocks.push_back(mask);
        }
        assert(blocks.size() == degree);
        for (size_t i = 0; i < blocks.size(); ++i) {
            assert(blocks[i] > 0 && blocks[i] < 4096 && std::popcount(static_cast<unsigned>(blocks[i])) == 4);
            for (size_t j = 0; j < i; ++j) {
                assert(std::popcount(static_cast<unsigned>(blocks[i] & blocks[j])) <= 2);
            }
        }
        ++input_links;
        for (int b = 0; b < 12; ++b) {
            std::vector<int> triples;
            Quadset arm;
            for (int mask : blocks) {
                int projected = compress(mask, b);
                if (mask & (1 << b)) {
                    triples.push_back(projected);
                } else {
                    arm.set(q_index.at(projected));
                }
            }
            if (degree == 49 && triples.size() < 16) {
                continue;
            }
            assert(triples.size() == 17 || (degree != 51 && triples.size() == 16));
            TripleSystem system(std::move(triples));
            bool located = false;
            for (auto& bucket : classes) {
                Isomorphisms maps(system, bucket.root, 1);
                if (!maps.result.empty()) {
                    bucket.add(image(arm, maps.result.front()), other);
                    located = true;
                    break;
                }
            }
            if (!located && !other) {
                classes.emplace_back(system);
                classes.back().add(arm, other);
            }
        }
    }
    return input_links;
}

#ifndef A13_LINK_JOIN_LIBRARY
int main(int argc, char** argv) {
    if (argc < 4) {
        return 2;
    }
    const char* mixed_path = nullptr;
    int overlap = 0;
    int other_degree = 51;
    for (int i = 4; i < argc; ++i) {
        const std::string arg = argv[i];
        if (arg == "--overlap" && i + 1 < argc) {
            overlap = std::stoi(argv[++i]);
            if (overlap < 0 || overlap > 34) {
                return 2;
            }
        } else if (arg == "--other-degree" && i + 1 < argc) {
            other_degree = std::stoi(argv[++i]);
            if (other_degree != 49 && other_degree != 51) {
                return 2;
            }
        } else if (arg.starts_with("--") || mixed_path) {
            return 2;
        } else {
            mixed_path = argv[i];
        }
    }
    setup();
    int target = std::stoi(argv[2]);
    std::ofstream witness(argv[3]);
    std::vector<LinkClass> classes;
    size_t input_links = load_links(classes, argv[1], false, 50);
    bool mixed = mixed_path != nullptr;
    if (!mixed && other_degree != 51) {
        return 2;
    }
    size_t other_links = mixed ? load_links(classes, mixed_path, true, other_degree) : 0;
    std::map<size_t, size_t> type_counts, arm_counts, other_counts;
    for (const auto& bucket : classes) {
        ++type_counts[bucket.root.blocks.size()];
        arm_counts[bucket.root.blocks.size()] += bucket.arms.size();
        other_counts[bucket.root.blocks.size()] += bucket.other_arms.size();
    }
    std::cerr << "input " << input_links;
    if (mixed) {
        std::cerr << " + " << other_links;
    }
    for (auto [pair_degree, count] : type_counts) {
        std::cerr << " degree " << pair_degree << " types " << count
                  << " arms " << arm_counts[pair_degree];
        if (mixed) {
            std::cerr << " + " << other_counts[pair_degree];
        }
    }
    std::cerr << std::endl;
    uint64_t total_pairs = 0, matching_pairs = 0, distinct_cores = 0, nodes = 0;
    for (const auto& bucket : classes) {
        std::set<std::vector<int>> seen;
        std::vector<Quadset> arms;
        for (const auto& [_, set] : bucket.arms) {
            arms.push_back(set);
        }
        std::vector<std::vector<Quadset>> orbit;
        const auto& other_arms = mixed ? bucket.other_arms : bucket.arms;
        for (const auto& [key, arm] : other_arms) {
            std::map<std::vector<int>, Quadset> images;
            for (const auto& p : bucket.aut) {
                auto transformed = image(arm, p);
                images.emplace(order_key(transformed), transformed);
            }
            orbit.emplace_back();
            for (auto& [_, set] : images) {
                orbit.back().push_back(set);
            }
        }
        for (size_t i = 0; i < arms.size(); ++i) {
            for (size_t j = mixed ? 0 : i; j < orbit.size(); ++j) {
                for (const auto& second : orbit[j]) {
                    ++total_pairs;
                    if ((arms[i] & second).count() != static_cast<size_t>(overlap)) {
                        continue;
                    }
                    ++matching_pairs;
                    Quadset blocked = arms[i] | second;
                    if (!seen.insert(order_key(blocked)).second) {
                        continue;
                    }
                    ++distinct_cores;
                    Core pool;
                    for (int k = 0; k < PENTADS; ++k) {
                        if ((blocked & faces[k]).none()) {
                            pool.set(k);
                        }
                    }
                    Completion completion;
                    int need = target - 50 - (mixed ? other_degree : 50) + overlap +
                               static_cast<int>(bucket.root.blocks.size());
                    if (need < 0) {
                        return 2;
                    }
                    bool solved = completion.visit(pool, need);
                    nodes += completion.nodes;
                    if (!solved) {
                        continue;
                    }
                    std::vector<int> result = completion.chosen;
                    for (int triple : bucket.root.blocks) {
                        result.push_back(triple | (3 << 11));
                    }
                    for (size_t k = arms[i]._Find_first(); k < QUADS; k = arms[i]._Find_next(k)) {
                        result.push_back(quads[k] | (1 << 11));
                    }
                    for (size_t k = second._Find_first(); k < QUADS; k = second._Find_next(k)) {
                        if (!arms[i].test(k)) {
                            result.push_back(quads[k] | (1 << 12));
                        }
                    }
                    assert(result.size() == static_cast<size_t>(target));
                    std::sort(result.begin(), result.end());
                    for (int value : result) {
                        witness << value << '\n';
                    }
                    std::cerr << "SAT " << target << " after " << distinct_cores << " cores\n";
                    return 0;
                }
            }
        }
    }
    std::cerr << "UNSAT " << target << ": " << total_pairs << " pairs, " << matching_pairs;
    if (overlap == 0) {
        std::cerr << " disjoint";
    } else {
        std::cerr << " with overlap " << overlap;
    }
    std::cerr << ", " << distinct_cores << " distinct cores, " << nodes << " completion nodes\n";
    return 0;
}
#endif
