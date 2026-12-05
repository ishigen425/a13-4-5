// Enumerate maximal degree-48 links with two incident pairs of degree 17.
#define A13_LINK_JOIN_LIBRARY
#include "a13_high_link_join.cpp"

using Counts = std::array<int, N>;
using PairCounts = std::array<Counts, N>;

struct Search {
    TripleSystem fixed;
    std::array<Quadset, QUADS> compatible;
    std::array<Quadset, N> at_point;
    std::array<std::array<Quadset, N>, N> at_pair;
    std::array<std::vector<int>, QUADS> points;
    std::array<std::vector<std::pair<int, int>>, QUADS> pairs;
    Counts lower{}, upper{}, degrees{};
    PairCounts used{};
    std::ofstream out;
    std::vector<int> chosen;
    uint64_t limit, nodes = 0, solutions = 0;
    bool bounded = false;

    Search(std::vector<int> triples, uint64_t fuel, const char* output)
        : fixed(std::move(triples)), out(output), limit(fuel) {
        if (!out) throw std::runtime_error("cannot open arm output");
        for (int p = 0; p < N; ++p) {
            int degree = 0;
            for (int w : fixed.blocks) degree += w >> p & 1;
            lower[p] = 13 - degree;
            upper[p] = 17 - degree;
        }
    }

    Quadset initialize() {
        Quadset pool;
        for (int i = 0; i < QUADS; ++i) {
            const int word = quads[i];
            if (std::any_of(fixed.blocks.begin(), fixed.blocks.end(),
                            [&](int triple) { return (word & triple) == triple; })) continue;
            pool.set(i);
            for (int p = 0; p < N; ++p) if (word >> p & 1) {
                points[i].push_back(p);
                at_point[p].set(i);
                for (int q = p + 1; q < N; ++q) if (word >> q & 1) {
                    pairs[i].emplace_back(p, q);
                    at_pair[p][q].set(i);
                }
            }
            for (int j = 0; j < QUADS; ++j)
                if (std::popcount(static_cast<unsigned>(word & quads[j])) < 3) compatible[i].set(j);
        }
        return pool;
    }

    bool pick(int id, Quadset pool, Quadset missing, int left) {
        for (int p : points[id]) if (degrees[p] == upper[p]) return true;
        for (auto [p, q] : pairs[id]) if (used[p][q] == 4) return true;
        for (int p : points[id]) if (++degrees[p] == upper[p]) pool &= ~at_point[p];
        for (auto [p, q] : pairs[id]) if (++used[p][q] == 4) pool &= ~at_pair[p][q];
        chosen.push_back(id);
        const bool complete = visit(pool & compatible[id], missing & compatible[id], left - 1);
        chosen.pop_back();
        for (int p : points[id]) --degrees[p];
        for (auto [p, q] : pairs[id]) --used[p][q];
        return complete;
    }

    bool visit(Quadset pool, Quadset missing, int left) {
        if (++nodes > limit) { bounded = true; return false; }
        if (pool.count() < static_cast<unsigned>(left)) return true;
        if (left <= 14) {
            int lower_sum = 0;
            for (int p = 0; p < N; ++p) {
                const int have = degrees[p];
                const int possible = std::min(left, static_cast<int>((pool & at_point[p]).count()));
                if (have + possible < lower[p]) return true;
                lower_sum += std::max(0, lower[p] - have);
            }
            if (lower_sum > 4 * left) return true;
        }
        if (left == 0) {
            if (missing.any()) return true;
            ++solutions;
            for (int t : fixed.blocks) out << (t | (1 << N)) << ' ';
            for (int id : chosen) out << quads[id] << ' ';
            out << '\n';
            return true;
        }
        Quadset pivot;
        if (left <= 10) {
            std::size_t fewest = 3;
            for (auto id = missing._Find_first(); id < QUADS; id = missing._Find_next(id)) {
                const Quadset options = pool & ~compatible[id];
                const auto count = options.count();
                if (!count) return true;
                if (count < fewest) {
                    fewest = count;
                    pivot = options;
                }
            }
        }
        std::array<int, QUADS> order, bounds;
        int size = 0, colors = 0;
        Quadset uncolored = pool;
        while (uncolored.any()) {
            ++colors;
            Quadset group = uncolored;
            while (group.any()) {
                const auto id = group._Find_first();
                order[size] = id;
                bounds[size++] = colors;
                uncolored.reset(id);
                group &= uncolored & ~compatible[id];
            }
        }
        if (colors < left) return true;
        if (pivot.any()) {
            for (auto id = pivot._Find_first(); id < QUADS; id = pivot._Find_next(id)) {
                if (!pick(id, pool, missing, left)) return false;
                pool.reset(id);
            }
        } else {
            for (int i = size - 1; i >= 0 && bounds[i] >= left; --i) {
                if (!pick(order[i], pool, missing, left)) return false;
                pool.reset(order[i]);
            }
        }
        return true;
    }

    bool extend_second_anchor(const std::vector<int>& through_x, int anchor, Quadset initial) {
        Quadset missing = initial;
        Quadset pool = initial & ~at_point[anchor];
        for (int id : through_x) {
            chosen.push_back(id);
            missing &= compatible[id];
            pool &= compatible[id];
            for (int p : points[id]) if (++degrees[p] == upper[p]) pool &= ~at_point[p];
            for (auto [p, q] : pairs[id]) if (++used[p][q] == 4) pool &= ~at_pair[p][q];
        }
        const bool complete = visit(pool, missing, 31 - static_cast<int>(through_x.size()));
        for (int id : through_x) {
            for (int p : points[id]) --degrees[p];
            for (auto [p, q] : pairs[id]) --used[p][q];
        }
        chosen.clear();
        return complete;
    }
};

struct SecondAnchor {
    using Edges = uint64_t;

    Search& outer;
    const Quadset candidates;
    std::array<std::array<Edges, N>, N> edge{};
    std::array<std::vector<std::pair<Edges, int>>, 55> incidence;
    std::vector<int> through_x;
    int point;
    Edges available = 0;
    std::vector<int> unmatched;
    uint64_t nodes = 0, covers = 0;

    SecondAnchor(Search& search, Quadset initial, int x) : outer(search), candidates(initial), point(x) {
        int index = 0;
        for (int i = 0; i < N; ++i) {
            if (i == point) continue;
            if (outer.fixed.third[i][point] < 0) unmatched.push_back(i);
            for (int j = i + 1; j < N; ++j) {
                if (j == point) continue;
                edge[i][j] = edge[j][i] = Edges{1} << index++;
                if (outer.fixed.third[i][j] != point) available |= edge[i][j];
            }
        }
        const auto choices = candidates & search.at_point[point];
        for (auto id = choices._Find_first(); id < QUADS; id = choices._Find_next(id)) {
            Edges edges = 0;
            for (auto [u, v] : outer.pairs[id]) if (u != point && v != point) edges |= edge[u][v];
            assert(std::popcount(edges) == 3 && (edges & available) == edges);
            for (Edges b = edges; b; b &= b - 1)
                incidence[std::countr_zero(b)].emplace_back(edges, id);
        }
    }

    bool visit(Edges pool) {
        ++nodes;
        if (!pool) {
            ++covers;
            return outer.extend_second_anchor(through_x, point, candidates);
        }
        std::size_t fewest = N;
        int branch = -1;
        for (Edges b = pool; b; b &= b - 1) {
            const int bit = std::countr_zero(b);
            std::size_t count = 0;
            for (auto [edges, id] : incidence[bit]) count += (edges & pool) == edges;
            if (!count) return true;
            if (count < fewest) {
                fewest = count;
                branch = bit;
                if (count == 1) break;
            }
        }
        for (auto [edges, id] : incidence[branch]) if ((edges & pool) == edges) {
            through_x.push_back(id);
            const bool complete = visit(pool ^ edges);
            through_x.pop_back();
            if (!complete) return false;
        }
        return true;
    }

    std::set<Edges> leaves() {
        std::set<Edges> result;
        if (unmatched.size() == 2) {
            const auto [a, b] = std::pair(unmatched[0], unmatched[1]);
            for (int center = 0; center < N; ++center)
                if (center != point && center != a && center != b)
                    result.insert(edge[a][center] | edge[b][center]);
            return result;
        }
        assert(unmatched.empty());
        const auto add_cycle = [&](int a, int b, int c, int d) {
            const Edges leave = edge[a][b] | edge[b][c] | edge[c][d] | edge[d][a];
            if ((available & leave) == leave) result.insert(leave);
        };
        for (int a = 0; a < N; ++a) if (a != point)
            for (int b = a + 1; b < N; ++b) if (b != point)
                for (int c = b + 1; c < N; ++c) if (c != point)
                    for (int d = c + 1; d < N; ++d) if (d != point) {
                        add_cycle(a, b, c, d);
                        add_cycle(a, b, d, c);
                        add_cycle(a, c, b, d);
                    }
        return result;
    }

    bool run() {
        for (Edges leave : leaves()) if (!visit(available ^ leave)) return false;
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::vector<int> triples;
    std::bitset<MASKS> seen_pairs;
    for (unsigned t; std::cin >> t;) {
        if (t >= MASKS || std::popcount(t) != 3) return 2;
        for (unsigned bits = t; bits; bits &= bits - 1) {
            const unsigned pair = t ^ (bits & -bits);
            if (seen_pairs[pair]) return 2;
            seen_pairs.set(pair);
        }
        triples.push_back(t);
    }
    if (triples.size() != 17 || !std::cin.eof()) return 2;
    setup();
    Search search(triples, std::stoull(argv[1]), argv[2]);
    const Quadset pool = search.initialize();
    assert(pool.count() == 194);
    const auto automorphisms = Isomorphisms(search.fixed, search.fixed, 1000000).result;
    for (int point = 0; point < N; ++point) {
        if (std::any_of(automorphisms.begin(), automorphisms.end(),
                        [&](const Perm& image) { return image[point] < point; })) continue;
        SecondAnchor anchor(search, pool, point);
        const auto old_nodes = search.nodes;
        const auto old_solutions = search.solutions;
        const bool complete = anchor.run();
        std::cout << "point " << point << " leaves " << anchor.leaves().size()
                  << " covers " << anchor.covers << " projection nodes " << anchor.nodes
                  << " arm nodes " << search.nodes - old_nodes << " solutions "
                  << search.solutions - old_solutions << std::endl;
        if (!complete) break;
    }
    std::cout << argv[3] << ' ' << (search.bounded ? "bounded" : "exhausted") << " nodes "
              << search.nodes << " solutions " << search.solutions << '\n';
    return search.bounded ? 1 : 0;
}
