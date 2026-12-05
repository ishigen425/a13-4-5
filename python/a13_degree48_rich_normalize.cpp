// Validate and canonically relabel maximal degree-48 link decompositions.
#define A13_LEAVE_NORMALIZE_LIBRARY
#include "a13_degree48_normalize.cpp"

#include <cassert>
#include <map>

using Link = std::array<unsigned short, 48>;

struct LinkHash {
    std::size_t operator()(const Link& link) const {
        std::size_t result = 0xcbf29ce484222325ULL;
        for (auto w : link) result = (result ^ w) * 0x100000001b3ULL;
        return result;
    }
};

struct LinkCertificate : Certificate {
    LinkCertificate(const Leave& leave, const Link& quads) : Certificate(leave), link(quads) {}

    Link canonical_link(Color colors = {}) const {
        colors = refine(colors);
        const int classes = 1 + *std::max_element(colors.begin(), colors.end());
        if (classes == N) {
            Link image;
            for (unsigned i = 0; i < link.size(); ++i) {
                unsigned moved = 0;
                for (unsigned w = link[i]; w; w &= w - 1) moved |= 1u << colors[std::countr_zero(w)];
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
        Link best;
        best.fill(1 << N);
        for (int v = 0; v < N; ++v) if (colors[v] == choice) {
            Color child = colors;
            child[v] = classes;
            best = std::min(best, canonical_link(child));
        }
        return best;
    }

    const Link& link;
};

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    std::ofstream out(argv[1]);
    if (!out) return 2;
    std::vector<unsigned> triples, quads;
    for (unsigned w = 0; w < (1u << N); ++w) {
        if (std::popcount(w) == 3) triples.push_back(w);
        if (std::popcount(w) == 4) quads.push_back(w);
    }
    std::vector<std::array<unsigned, 4>> faces;
    for (unsigned q : quads) {
        std::array<unsigned, 4> row;
        auto it = row.begin();
        for (unsigned bits = q; bits; bits &= bits - 1) *it++ = q ^ (bits & -bits);
        faces.push_back(row);
    }
    std::unordered_set<Link, LinkHash> distinct;
    std::map<Link, std::string> normalized;
    uint64_t total = 0;
    for (int file = 2; file < argc; ++file) {
        std::ifstream input(argv[file]);
        if (!input) return 2;
        unsigned first;
        uint64_t rows = 0;
        while (input >> first) {
            Link link;
            for (unsigned i = 0; i < link.size(); ++i) {
                unsigned w = first;
                if ((i && !(input >> w)) || w >= (1u << N) || std::popcount(w) != 4) return 2;
                link[i] = w;
            }
            ++rows;
            std::sort(link.begin(), link.end());
            if (!distinct.insert(link).second) continue;
            std::bitset<1 << N> covered;
            std::array<int, N> degree{};
            for (unsigned w : link) for (unsigned bits = w; bits; bits &= bits - 1) {
                const unsigned t = w ^ (bits & -bits);
                if (covered.test(t)) return 2;
                covered.set(t);
                ++degree[std::countr_zero(bits)];
            }
            std::sort(degree.begin(), degree.end());
            if (degree.front() < 13 || degree.back() != 17 || degree[N-2] != 17) return 2;
            for (const auto& row : faces)
                if (!covered[row[0]] && !covered[row[1]] && !covered[row[2]] && !covered[row[3]]) return 2;
            Leave leave;
            auto place = leave.begin();
            for (unsigned t : triples) if (!covered[t]) *place++ = t;
            assert(place == leave.end());
            std::string profile;
            for (int d : degree) if (d < 17) profile.push_back('0' + 17 - d);
            normalized.try_emplace(LinkCertificate(leave, link).canonical_link(), profile);
        }
        if (!input.eof()) return 2;
        total += rows;
        std::cout << argv[file] << " rows " << rows << std::endl;
    }
    std::map<std::string, std::size_t> profiles;
    for (const auto& [link, profile] : normalized) {
        ++profiles[profile];
        for (unsigned i = 0; i < link.size(); ++i) out << (i ? " " : "") << link[i];
        out << '\n';
    }
    for (const auto& [profile, count] : profiles) std::cout << profile << ' ' << count << '\n';
    std::cout << "rows " << total << " distinct " << distinct.size() << " links " << normalized.size() << '\n';
}
