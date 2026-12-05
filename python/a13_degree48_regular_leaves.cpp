#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Bits = std::uint64_t;
constexpr int n = 12;
constexpr int all = (1 << n) - 1;
constexpr int target = 7;

struct Graphs {
    std::map<std::tuple<int, int, int>, std::vector<Bits>> cache;
    std::array<std::vector<std::pair<int, int>>, 11> edges;
    std::array<std::array<Bits, 10>, 11> first;

    Graphs() {
        for (int m = 0; m <= 10; ++m)
            for (int a = 0; a < m; ++a) {
                first[m][a] = Bits(1) << edges[m].size();
                for (int b = a + 1; b < m; ++b) edges[m].emplace_back(a, b);
            }
    }

    void grow(std::vector<Bits>& out, int m, int v, int left, int odd, Bits selected,
              std::array<int, 10>& degrees) {
        if (!left) {
            if (!odd) out.push_back(selected);
            return;
        }
        const int pending = m - v;
        if (pending < 2 || left > pending * (pending - 1) / 2 || std::popcount((unsigned)odd) > 2 * left)
            return;

        const int bit = 1 << v;
        const int want = !!(odd & bit);
        const int later = pending - 1;
        int allowed = 0;
        for (int i = 0; i < later; ++i)
            if (degrees[v + i + 1] < 4) allowed |= 1 << i;
        for (int add = allowed; ; add = (add - 1) & allowed) {
            const int count = std::popcount((unsigned)add);
            if ((count & 1) == want && count <= left && count + degrees[v] <= 4) {
                for (unsigned b = add; b; b &= b - 1)
                    ++degrees[v + std::countr_zero(b) + 1];
                grow(out, m, v + 1, left - count, (odd ^ (want ? bit : 0)) ^ (add << (v + 1)),
                     selected | (first[m][v] * add), degrees);
                for (unsigned b = add; b; b &= b - 1)
                    --degrees[v + std::countr_zero(b) + 1];
            }
            if (!add) break;
        }
    }

    const std::vector<Bits>& get(int m, int count, int odd_count) {
        const auto key = std::tuple(m, count, odd_count);
        auto [at, fresh] = cache.try_emplace(key);
        if (fresh) {
            std::array<int, 10> degrees{};
            grow(at->second, m, 0, count, (1 << odd_count) - 1, 0, degrees);
        }
        return at->second;
    }
};

struct Search {
    Graphs graphs;
    std::array<int, n> degree{};
    std::array<std::array<int,n>,n> pair_degree{};
    std::array<bool, 1 << n> triangle{};
    std::vector<int> chosen;
    std::ofstream output;
    std::chrono::steady_clock::time_point deadline;
    bool maximal = false, stopped = false;
    std::uint64_t nodes = 0, options = 0, leaves = 0;

    static int first(unsigned bits) { return std::countr_zero(bits); }

    bool take(int a, int b, int c) {
        if (degree[a] == target || degree[b] == target || degree[c] == target) return false;
        if (pair_degree[a][b] == 4 || pair_degree[a][c] == 4 || pair_degree[b][c] == 4) return false;
        const int x = 1 << a, y = 1 << b, z = 1 << c;
        const int t = x|y|z;
        if (maximal) {
            for (int pending = all ^ t; pending; pending &= pending - 1) {
                const int w = pending & -pending;
                if (triangle[x|y|w] && triangle[x|z|w] && triangle[y|z|w]) return false;
            }
        }
        ++degree[a]; ++degree[b]; ++degree[c];
        ++pair_degree[a][b]; ++pair_degree[b][a];
        ++pair_degree[a][c]; ++pair_degree[c][a];
        ++pair_degree[b][c]; ++pair_degree[c][b];
        triangle[t] = true;
        chosen.push_back(t);
        return true;
    }

    void undo() {
        unsigned t = chosen.back();
        chosen.pop_back();
        triangle[t] = false;
        const int a = first(t); t &= t - 1;
        const int b = first(t); t &= t - 1;
        const int c = first(t);
        --degree[a]; --degree[b]; --degree[c];
        --pair_degree[a][b]; --pair_degree[b][a];
        --pair_degree[a][c]; --pair_degree[c][a];
        --pair_degree[b][c]; --pair_degree[c][b];
    }

    void solve(int remaining, int seen) {
        ++nodes;
        if ((nodes & 4095) == 0 && std::chrono::steady_clock::now() >= deadline) stopped = true;
        if (stopped) return;
        if (!remaining) {
            ++leaves;
            if (output.is_open()) {
                for (int t : chosen) output << t << ' ';
                output << '\n';
            }
            return;
        }
        const int m = std::popcount((unsigned)remaining) - 1;
        int selected = -1;
        std::array<int, 10> order{};
        const std::vector<Bits>* graphs_for_selected = nullptr;
        for (int out = remaining; out; out &= out - 1) {
            const int v = first(out);
            int endpoints = remaining ^ (1 << v), odd = 0;
            for (int rest = endpoints; rest; rest &= rest - 1) {
                const int w = first(rest);
                if (pair_degree[v][w] % 2) odd |= 1 << w;
            }
            const int count = target - degree[v];
            const auto& graphs_for_v = graphs.get(m, count, std::popcount((unsigned)odd));
            if (graphs_for_v.empty()) return;
            if (!graphs_for_selected || graphs_for_v.size() < graphs_for_selected->size()) {
                selected = v;
                graphs_for_selected = &graphs_for_v;
                int i = 0;
                for (int rest = odd; rest; rest &= rest - 1) order[i++] = first(rest);
                for (int rest = endpoints ^ odd; rest; rest &= rest - 1) order[i++] = first(rest);
            }
            if (graphs_for_selected->size() == 1) break;
        }
        const int other = remaining ^ (1 << selected);
        const int anonymous = other & ~seen;
        for (Bits g : *graphs_for_selected) {
            ++options;
            if ((options & 16383) == 0 && std::chrono::steady_clock::now() >= deadline) stopped = true;
            if (stopped) return;
            int used = 1 << selected;
            for (Bits row = g; row; row &= row - 1) {
                auto [a,b] = graphs.edges[m][std::countr_zero(row)];
                used |= (1 << order[a]) | (1 << order[b]);
            }
            const int new_choices = anonymous & used;
            if (new_choices && ((anonymous & ((1 << (std::bit_width((unsigned)new_choices))) - 1)) != new_choices)) continue;
            const auto back = chosen.size();
            bool permits = true;
            for (Bits row = g; row; row &= row - 1) {
                auto [a,b] = graphs.edges[m][std::countr_zero(row)];
                if (!take(selected, order[a], order[b])) {
                    permits = false;
                    break;
                }
            }
            if (permits) solve(other, seen | used);
            while (chosen.size() > back) undo();
        }
    }

    Search(int seconds, const char* filename, bool want_maximal)
        : deadline(std::chrono::steady_clock::now() + std::chrono::seconds(seconds)),
          maximal(want_maximal) {
        if (filename && std::string(filename) != "-") {
            output.open(filename);
            if (!output) throw std::runtime_error("cannot write regular leave output");
        }
    }

    int initial_cycle(const std::vector<int>& cycle) {
        int involved = 1;
        for (unsigned i=0; i<cycle.size(); ++i) {
            if (!take(0, cycle[i], cycle[(i+1)%cycle.size()])) std::abort();
            involved |= 1 << cycle[i];
        }
        return involved;
    }
};

int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) return 2;
    Search S(std::stoi(argv[2]), argc >= 4 ? argv[3] : nullptr, argc == 5);
    const int shape = std::stoi(argv[1]);
    int seen;
    switch (shape) {
    case 1: seen = S.initial_cycle({1,2,3,4,5,6,7}); break;
    case 2: seen = S.initial_cycle({1,2,3}) | S.initial_cycle({4,5,6,7}); break;
    case 3: seen = S.initial_cycle({1,2,3}) | S.initial_cycle({1,4,5,6}); break;
    case 4: seen = S.initial_cycle({1,2,3}) | S.initial_cycle({1,4,2,5}); break;
    default: return 2;
    }
    S.solve(all ^ 1, seen);
    std::cout << "shape " << shape << ' ' << (S.stopped ? "bounded" : "exact") << " nodes "
              << S.nodes << " candidates " << S.options << " leaves " << S.leaves << '\n';
}
