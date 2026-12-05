// Enumerate tetrahedron-free even leaves with prescribed degrees and a degree-four vertex.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

constexpr int n = 12;
constexpr int maxChoices = 1024;
using Choices = std::bitset<maxChoices>;

struct Square {
    std::array<int, 4> cycle;
    std::array<int, 4> triangles;
    std::array<int, n> wedge{};
    int neighbors = 0;
};

class Search {
    using Clock = std::chrono::steady_clock;
    int low;
    int lowMask;
    std::array<int, n> target{};
    std::array<int, n> degree{};
    std::array<std::vector<Square>, n> squares;
    std::array<std::array<std::array<Choices, 79>, n>, n> supports;
    std::array<std::array<int, n>, n> pairId{};
    std::array<uint64_t, 1 << n> highPairParity{};
    std::array<std::array<uint64_t, n>, n> highPairBit{};
    std::bitset<1 << n> triangle;
    std::array<unsigned char, 1 << n> pair_degree{}, pair_cap{};
    std::array<int, 9> colors{};
    std::array<int, n> deficit{};
    std::array<std::vector<std::pair<int, int>>, 11> graphEdges;
    std::array<std::array<uint64_t, 11>, 11> firstEdge{};
    std::map<std::tuple<int, int, int>, std::vector<uint64_t>> graphMasks;
    std::uint64_t terminalNodes = 0;
    std::vector<int> selected;
    std::ofstream output;
    Clock::time_point deadline;
    bool stopped = false;
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;
    uint64_t highParity = 0;

    static int first(int x) { return std::countr_zero(static_cast<unsigned>(x)); }

    static int firstSeveral(int points, int howMany) {
        int answer = 0;
        for (; howMany > 0; --howMany) {
            int bit = points & -points;
            answer |= bit;
            points ^= bit;
        }
        return answer;
    }

    int quotientKey(const Square &square, int anonymous) const {
        int best = 1 << 22;
        for (int start = 0; start < 4; ++start) {
            for (int direction : {-1, 1}) {
                int code = 0;
                for (int i = 0; i < 4; ++i) {
                    int vertex = square.cycle[(start + direction * i + 4) % 4];
                    code = 32 * code + ((anonymous >> vertex & 1) ? n + deficit[vertex] : vertex);
                }
                best = std::min(best, code);
            }
        }
        return best;
    }

    bool can_add(int t) const {
        const int a = t & -t;
        const int b = (t ^ a) & -(t ^ a);
        const int c = t ^ a ^ b;
        for (int pair : {a | b, a | c, b | c})
            if (pair_degree[pair] == pair_cap[pair]) return false;
        for (int rest = ((1 << n) - 1) ^ t; rest; rest &= rest - 1) {
            const int j = rest & -rest;
            if (triangle.test(a | b | j) && triangle.test(a | c | j) && triangle.test(b | c | j))
                return false;
        }
        return true;
    }

    void add(int t, int change) {
        triangle.set(t, change > 0);
        highParity ^= highPairParity[t];
        for (int unprocessed = t; unprocessed; unprocessed &= unprocessed - 1) {
            const int bit = unprocessed & -unprocessed;
            degree[first(bit)] += change;
            pair_degree[t ^ bit] += change;
        }
        if (change == 1) selected.push_back(t);
        else selected.pop_back();
    }

    void writeLeaf() {
        auto ordered = selected;
        std::sort(ordered.begin(), ordered.end());
        for (int t : ordered) output << t << ' ';
        output << '\n';
        ++leaves;
    }

    void graph_rows(std::vector<uint64_t>& out, int m, int v, int left, unsigned odd, uint64_t used) {
        if (!left) {
            if (!odd) out.push_back(used);
            return;
        }
        const int rest = m - v;
        if (rest < 2 || left > rest * (rest - 1) / 2 || std::popcount(odd) > 2 * left) return;
        const int parity = (odd >> v) & 1u;
        const unsigned full = (1u << (rest - 1)) - 1;
        for (unsigned add = full; ; add = (add - 1) & full) {
            const int count = std::popcount(add);
            if ((count & 1) == parity && count <= left)
                graph_rows(out, m, v + 1, left - count,
                           odd ^ (parity << v) ^ (add << (v + 1)), used | (firstEdge[m][v] * add));
            if (!add) break;
        }
    }

    const std::vector<uint64_t>& graph_options(int m, int left, int odd) {
        auto [entry, fresh] = graphMasks.try_emplace(std::tuple(m, left, odd));
        if (fresh) graph_rows(entry->second, m, 0, left, (1u << odd) - 1, 0);
        return entry->second;
    }

    // Assign all still-unselected triangles through one positive-deficit vertex.
    void finishHigh(int remaining, int seen) {
        if (stopped) return;
        ++terminalNodes;
        if ((terminalNodes & 8191) == 0 && Clock::now() >= deadline) stopped = true;
        if (!remaining) {
            if (highParity == 0) writeLeaf();
            return;
        }
        const int m = std::popcount(static_cast<unsigned>(remaining)) - 1;
        int vertex = -1;
        std::array<int, 10> others{};
        const std::vector<uint64_t>* options = nullptr;
        for (int pending = remaining; pending; pending &= pending - 1) {
            const int v = first(pending);
            const int left = target[v] - degree[v];
            if (left < 0 || left > m * (m - 1) / 2) return;
            const int neighbors = remaining ^ (1 << v);
            int odd = 0;
            for (int rest = neighbors; rest; rest &= rest - 1) {
                const int w = first(rest);
                if (highParity & highPairBit[v][w]) odd |= 1 << w;
            }
            const auto& found = graph_options(m, left, std::popcount(static_cast<unsigned>(odd)));
            if (found.empty()) return;
            if (!options || found.size() < options->size()) {
                options = &found;
                vertex = v;
                int i = 0;
                for (int rest = odd; rest; rest &= rest - 1) others[i++] = first(rest);
                for (int rest = neighbors ^ odd; rest; rest &= rest - 1) others[i++] = first(rest);
            }
        }
        const int other = remaining ^ (1 << vertex);
        std::uint64_t graph_tests = 0;
        for (uint64_t graph : *options) {
            if ((++graph_tests & 16383) == 0 && Clock::now() >= deadline) stopped = true;
            if (stopped) return;
            int involved = 1 << vertex;
            for (uint64_t rest = graph; rest; rest &= rest - 1) {
                auto [i, j] = graphEdges[m][std::countr_zero(rest)];
                involved |= (1 << others[i]) | (1 << others[j]);
            }
            bool canonical = true;
            for (int beta = 1; beta <= 4; ++beta) {
                const int unused = colors[beta] & other & ~seen;
                const int used = unused & involved;
                if (used != firstSeveral(unused, std::popcount(static_cast<unsigned>(used)))) {
                    canonical = false;
                    break;
                }
            }
            if (!canonical) continue;
            const auto old = selected.size();
            bool possible = true;
            for (uint64_t rest = graph; rest; rest &= rest - 1) {
                auto [i, j] = graphEdges[m][std::countr_zero(rest)];
                const int x = others[i];
                const int y = others[j];
                const int t = (1 << vertex) | (1 << x) | (1 << y);
                if (degree[x] == target[x] || degree[y] == target[y] || !can_add(t)) {
                    possible = false;
                    break;
                }
                add(t, 1);
            }
            if (possible) finishHigh(other, seen | involved);
            while (selected.size() > old) add(selected.back(), -1);
        }
    }

    void solve(const std::array<Choices, n> &possible, int done, int seen) {
        ++nodes;
        if ((nodes & 8191) == 0 && Clock::now() >= deadline) stopped = true;
        if (stopped) return;
        int other = lowMask ^ done;
        if (!other) {
            finishHigh(((1 << n) - 1) ^ lowMask, seen);
            return;
        }
        int boundary = other & seen;
        int vertex = first(boundary ? boundary : other);
        std::size_t count = possible[vertex].count();
        for (int work = boundary; work; work &= work - 1) {
            int u = first(work);
            auto available = possible[u].count();
            if (available < count) {
                vertex = u;
                count = available;
            }
        }
        if (!count) return;
        int vbit = 1 << vertex;
        int pending = other ^ vbit;
        int free = pending & ~seen;
        std::unordered_set<int> quotient;
        const Choices &column = possible[vertex];
        for (std::size_t i = column._Find_first(); i < maxChoices && !stopped; i = column._Find_next(i)) {
            const auto &square = squares[vertex][i];
            int anonymous = free & square.neighbors;
            int newPoints = std::popcount(static_cast<unsigned>(anonymous));
            if (anonymous != firstSeveral(free, newPoints)) continue;
            // The unused points in a deficit class remain interchangeable.
            bool canonical = true;
            for (int beta = 1; beta <= 8; ++beta) {
                const int unused = colors[beta] & ~seen;
                const int used = unused & square.neighbors;
                const int count = std::popcount(static_cast<unsigned>(used));
                if (used != firstSeveral(unused, count)) {
                    canonical = false;
                    break;
                }
                anonymous |= used;
                newPoints += count;
            }
            if (!canonical) continue;
            if (newPoints > 1 && !quotient.insert(quotientKey(square, anonymous)).second) continue;
            auto next = possible;
            bool hasSupport = true;
            for (int w = pending; w; w &= w - 1) {
                int u = first(w);
                next[u] &= supports[u][vertex][square.wedge[u]];
                if (next[u].none()) {
                    hasSupport = false;
                    break;
                }
            }
            if (!hasSupport) continue;
            int added = 0;
            bool tooMany = false;
            for (int t : square.triangles) {
                if ((t & done) == 0) {
                    if (!can_add(t)) {
                        tooMany = true;
                        break;
                    }
                    add(t, 1);
                    ++added;
                }
            }
            for (int h = low; h < n; ++h) {
                if (degree[h] > target[h]) tooMany = true;
            }
            if (!tooMany) solve(next, done | vbit, seen | square.neighbors | vbit);
            while (added-- > 0) add(selected.back(), -1);
        }
    }

public:
    Search(const std::string &profile, int seconds, const std::string &path)
      : low(n - profile.size()), lowMask((1 << low) - 1), output(path),
        deadline(seconds > 0 ? Clock::now() + std::chrono::seconds(seconds) : Clock::time_point::max()) {
        if (!output) throw std::runtime_error("cannot open leave output");
        std::fill(target.begin(), target.begin() + low, 4);
        for (int h = low; h < n; ++h) {
            deficit[h] = profile[h - low] - '0';
            target[h] = 4 + 3 * deficit[h];
            colors[deficit[h]] |= 1 << h;
        }
        int label = 1;
        int highId = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                pairId[i][j] = pairId[j][i] = label++;
                // An even link graph with an incident degree k needs at least
                // k/2 other edges to complete the degrees of those k neighbors.
                pair_cap[(1 << i) | (1 << j)] = 2 * (std::min(target[i], target[j]) / 3);
                if (i >= low) {
                    highPairBit[i][j] = highPairBit[j][i] = uint64_t{1} << highId;
                    for (int k = 0; k < n; ++k) {
                        if (k != i && k != j) highPairParity[(1<<i)|(1<<j)|(1<<k)] |= uint64_t{1} << highId;
                    }
                    ++highId;
                }
            }
        }
        for (int m = 0; m < n - low; ++m) {
            for (int i = 0; i < m; ++i) {
                firstEdge[m][i] = uint64_t{1} << graphEdges[m].size();
                for (int j = i + 1; j < m; ++j) graphEdges[m].emplace_back(i, j);
            }
        }
        for (int v = 0; v < low; ++v) {
            for (int a = 0; a < n; ++a) {
                if (a == v) continue;
                for (int b = a + 1; b < n; ++b) {
                    if (b == v) continue;
                    for (int c = a + 1; c < n; ++c) {
                        if (c == b || c == v) continue;
                        for (int d = b + 1; d < n; ++d) {
                            if (d == c || d == v) continue;
                            Square option;
                            option.cycle = {a, b, c, d};
                            for (int j = 0; j < 4; ++j) {
                                int u = option.cycle[j];
                                int before = option.cycle[(j + 3) % 4];
                                int after = option.cycle[(j + 1) % 4];
                                option.wedge[u] = pairId[before][after];
                                option.neighbors |= 1 << u;
                                option.triangles[j] = (1 << v) | (1 << u) | (1 << after);
                            }
                            int id = squares[v].size();
                            for (int u = 0; u < low; ++u)
                                if (u != v) supports[v][u][option.wedge[u]].set(id);
                            squares[v].push_back(option);
                        }
                    }
                }
            }
            if (squares[v].size() != 990) std::abort();
        }
    }

    bool run() {
        std::array<Choices, n> possible;
        for (int j = 0; j < low; ++j)
            for (int i = 0; i < static_cast<int>(squares[j].size()); ++i) possible[j].set(i);
        solve(possible, 0, 0);
        std::cout << (stopped ? "timeout" : "exhausted") << " at " << nodes << " states, "
                  << leaves << " leaves before final isomorphism filtering, " << terminalNodes << " terminal states\n";
        return !stopped;
    }
};

int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "usage: degree48-leaves PROFILE SECONDS OUTPUT\n";
        return 2;
    }
    const std::string profile = argv[1];
    int sum = 0;
    int previous = 4;
    for (char digit : profile) {
        int value = digit - '0';
        if (value < 1 || value > previous) return 2;
        sum += value;
        previous = value;
    }
    if (sum != 12 || profile.size() >= n) return 2;
    Search search(profile, std::stoi(argv[2]), argv[3]);
    return search.run() ? 0 : 1;
}
