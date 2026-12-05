// Enumerate even 24-triangle leaves with vertex degrees prescribed by a degree-49 link.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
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
    std::array<int, 1 << n> highPairParity{};
    std::array<std::array<int, n>, n> highPairBit{};
    std::array<int, 9> colors{};
    std::array<int, n> deficit{};
    std::array<std::vector<std::pair<int, int>>, 8> graphEdges;
    std::array<std::array<std::array<std::vector<unsigned>, 128>, 22>, 8> graphMasks;
    std::uint64_t terminalNodes = 0;
    std::vector<int> selected;
    std::ofstream output;
    Clock::time_point deadline;
    bool stopped = false;
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;
    int highParity = 0;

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

    void add(int t, int change) {
        highParity ^= highPairParity[t];
        for (int unprocessed = t; unprocessed; unprocessed &= unprocessed - 1) {
            degree[first(unprocessed)] += change;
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

    // Assign all still-unselected triangles through one high vertex. Its
    // neighbor graph has prescribed edge count and odd-degree vertices.
    void finishHigh(int remaining) {
        if (stopped) return;
        ++terminalNodes;
        if ((terminalNodes & 8191) == 0 && Clock::now() >= deadline) stopped = true;
        if (!remaining) {
            if (highParity == 0) writeLeaf();
            return;
        }
        const int m = std::popcount(static_cast<unsigned>(remaining)) - 1;
        int vertex = -1;
        int bestLeft = 0;
        std::array<int, 7> others{};
        const std::vector<unsigned>* options = nullptr;
        for (int pending = remaining; pending; pending &= pending - 1) {
            const int v = first(pending);
            const int left = target[v] - degree[v];
            if (left < 0 || left > m * (m - 1) / 2) return;
            std::array<int, 7> neighbors{};
            unsigned odd = 0;
            int i = 0;
            for (int rest = remaining ^ (1 << v); rest; rest &= rest - 1) {
                const int w = first(rest);
                neighbors[i] = w;
                if (highParity & highPairBit[v][w]) odd |= 1u << i;
                ++i;
            }
            const auto& found = graphMasks[m][left][odd];
            if (found.empty()) return;
            if (!options || found.size() < options->size()) {
                options = &found;
                vertex = v;
                others = neighbors;
                bestLeft = left;
            }
        }
        for (unsigned graph : *options) {
            if (stopped) return;
            int added = 0;
            for (unsigned rest = graph; rest; rest &= rest - 1) {
                auto [i, j] = graphEdges[m][first(rest)];
                const int x = others[i];
                const int y = others[j];
                if (degree[x] == target[x] || degree[y] == target[y]) break;
                add((1 << vertex) | (1 << x) | (1 << y), 1);
                ++added;
            }
            if (added == bestLeft) finishHigh(remaining ^ (1 << vertex));
            while (added-- > 0) add(selected.back(), -1);
        }
    }

    void solve(const std::array<Choices, n> &possible, int done, int seen) {
        ++nodes;
        if ((nodes & 8191) == 0 && Clock::now() >= deadline) stopped = true;
        if (stopped) return;
        int other = lowMask ^ done;
        if (!other) {
            finishHigh(((1 << n) - 1) ^ lowMask);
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
            for (int t : square.triangles) {
                if ((t & done) == 0) {
                    add(t, 1);
                    ++added;
                }
            }
            bool tooMany = false;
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
                if (i >= low) {
                    highPairBit[i][j] = highPairBit[j][i] = 1 << highId;
                    for (int k = 0; k < n; ++k) {
                        if (k != i && k != j) highPairParity[(1<<i)|(1<<j)|(1<<k)] |= 1 << highId;
                    }
                    ++highId;
                }
            }
        }
        // The largest graph has seven vertices, so its 2^21 masks fit.
        for (int m = 0; m < n - low; ++m) {
            std::vector<unsigned> parity;
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < m; ++j) {
                    graphEdges[m].emplace_back(i, j);
                    parity.push_back((1u << i) | (1u << j));
                }
            const unsigned count = 1u << parity.size();
            std::vector<unsigned> accumulated(count);
            for (unsigned g = 0; g < count; ++g) {
                if (g) accumulated[g] = parity[first(g)] ^ accumulated[g & (g - 1)];
                graphMasks[m][std::popcount(g)][accumulated[g]].push_back(g);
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

    void run() {
        std::array<Choices, n> possible;
        for (int j = 0; j < low; ++j)
            for (int i = 0; i < static_cast<int>(squares[j].size()); ++i) possible[j].set(i);
        solve(possible, 0, 0);
        std::cout << (stopped ? "timeout" : "exhausted") << " at " << nodes << " states, "
                  << leaves << " leaves before final isomorphism filtering, " << terminalNodes << " terminal states\n";
    }
};

int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "usage: degree49-leaves PROFILE SECONDS OUTPUT\n";
        return 2;
    }
    const std::string profile = argv[1];
    int sum = 0;
    int previous = 8;
    for (char digit : profile) {
        int value = digit - '0';
        if (value < 1 || value > previous) return 2;
        sum += value;
        previous = value;
    }
    if (sum != 8) return 2;
    Search search(profile, std::stoi(argv[2]), argv[3]);
    search.run();
}
