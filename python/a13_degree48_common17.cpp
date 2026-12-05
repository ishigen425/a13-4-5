// Verify the catalogue of 17-triangle pair links on eleven points.
#define A13_LINK_JOIN_LIBRARY
#include "a13_high_link_join.cpp"

using Edges = uint64_t;

struct PairCatalogue {
    std::vector<TripleSystem> representatives;
    std::array<std::array<Edges, N>, N> edge{};
    std::array<std::vector<std::pair<Edges, int>>, 55> incidence;
    std::vector<int> chosen;
    Edges graph = 0;
    std::array<uint64_t, 2> counts{};
    uint64_t nodes = 0;

    PairCatalogue() {
        for (int a = 0, index = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b) {
                edge[a][b] = edge[b][a] = Edges{1} << index++;
                graph |= edge[a][b];
            }
        graph ^= edge[0][1] | edge[1][2] | edge[2][3] | edge[0][3];
        for (int a = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b)
                for (int c = b + 1; c < N; ++c) {
                    const Edges row = edge[a][b] | edge[a][c] | edge[b][c];
                    if ((graph & row) != row) continue;
                    const int triangle = (1 << a) | (1 << b) | (1 << c);
                    for (Edges bits = row; bits; bits &= bits - 1)
                        incidence[std::countr_zero(bits)].emplace_back(row, triangle);
                }
    }

    bool read(const char* filename) {
        std::ifstream input(filename);
        if (!input) return false;
        for (std::string line; std::getline(input, line);) {
            std::istringstream row(line);
            std::vector<int> triangles;
            Edges remaining = graph;
            for (unsigned t; row >> t;) {
                if (t >= MASKS || std::popcount(t) != 3) return false;
                const int a = std::countr_zero(t); t &= t - 1;
                const int b = std::countr_zero(t); t &= t - 1;
                const int c = std::countr_zero(t);
                const Edges used = edge[a][b] | edge[a][c] | edge[b][c];
                if ((remaining & used) != used) return false;
                remaining ^= used;
                triangles.push_back((1 << a) | (1 << b) | (1 << c));
            }
            if (remaining || !row.eof()) return false;
            representatives.emplace_back(std::move(triangles));
        }
        return representatives.size() == 2 &&
            Isomorphisms(representatives[0], representatives[1], 1).result.empty();
    }

    bool visit(Edges remaining) {
        ++nodes;
        if (!remaining) {
            TripleSystem system(chosen);
            for (unsigned i = 0; i < representatives.size(); ++i) {
                if (Isomorphisms(system, representatives[i], 1).result.empty()) continue;
                ++counts[i];
                return true;
            }
            return false;
        }
        int branch = -1;
        std::size_t fewest = N;
        for (Edges bits = remaining; bits; bits &= bits - 1) {
            const int edge_id = std::countr_zero(bits);
            std::size_t count = 0;
            for (auto [row, triangle] : incidence[edge_id]) count += (row & remaining) == row;
            if (!count) return true;
            if (count < fewest) {
                branch = edge_id;
                fewest = count;
                if (count == 1) break;
            }
        }
        for (auto [row, triangle] : incidence[branch]) if ((row & remaining) == row) {
            chosen.push_back(triangle);
            const bool complete = visit(remaining ^ row);
            chosen.pop_back();
            if (!complete) return false;
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    PairCatalogue catalogue;
    if (!catalogue.read(argv[1]) || !catalogue.visit(catalogue.graph)) return 2;
    std::cout << "exhausted nodes " << catalogue.nodes << " class sizes "
              << catalogue.counts[0] << ' ' << catalogue.counts[1] << '\n';
}
