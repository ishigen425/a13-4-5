// Enumerate labelled 48-, 49-, or 50-block point links with a fixed triple leave.
#include <algorithm>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>

constexpr int MaskLimit = 1 << 12;
constexpr int RowLimit = 495;
using Rows = std::bitset<RowLimit>;
using Faces = std::bitset<220>;

struct Search {
    std::vector<int> face_masks;
    std::vector<int> block_masks;
    std::vector<Rows> candidates;
    std::vector<Rows> conflicts;
    std::vector<Faces> covered;
    std::vector<std::vector<int>> incidence;
    std::vector<int> selected;
    uint64_t nodes = 0;
    uint64_t solutions = 0;
    uint64_t limit;
    bool write_links;

    Search(const std::vector<int>& leave, uint64_t bound, bool write)
        : limit(bound), write_links(write) {
        int face_index[MaskLimit];
        std::fill_n(face_index, MaskLimit, -1);
        for (int mask = 0; mask < MaskLimit; ++mask) {
            if (std::popcount(static_cast<unsigned>(mask)) == 3 &&
                std::find(leave.begin(), leave.end(), mask) == leave.end()) {
                face_index[mask] = static_cast<int>(face_masks.size());
                face_masks.push_back(mask);
            }
        }
        candidates.resize(face_masks.size());
        incidence.resize(face_masks.size());
        for (int mask = 0; mask < MaskLimit; ++mask) {
            if (std::popcount(static_cast<unsigned>(mask)) != 4) {
                continue;
            }
            Faces faces;
            for (int bits = mask; bits; bits &= bits - 1) {
                int face = face_index[mask ^ (bits & -bits)];
                if (face >= 0) {
                    faces.set(face);
                }
            }
            if (faces.count() != 4) {
                continue;
            }
            int row = static_cast<int>(block_masks.size());
            block_masks.push_back(mask);
            covered.push_back(faces);
            for (int bits = mask; bits; bits &= bits - 1) {
                int face = face_index[mask ^ (bits & -bits)];
                candidates[face].set(row);
                incidence[face].push_back(row);
            }
        }
        for (int mask : block_masks) {
            Rows incompatible;
            for (int bits = mask; bits; bits &= bits - 1) {
                incompatible |= candidates[face_index[mask ^ (bits & -bits)]];
            }
            conflicts.push_back(incompatible);
        }
    }

    bool visit(const Rows& rows, const Faces& faces) {
        ++nodes;
        if (nodes == limit) {
            return false;
        }
        if (faces.none()) {
            ++solutions;
            if (write_links) {
                auto result = selected;
                std::sort(result.begin(), result.end());
                for (int row : result) {
                    std::cout << block_masks[row] << ' ';
                }
                std::cout << '\n';
            }
            return true;
        }
        size_t best = 11;
        int branch = -1;
        for (size_t face = 0; face < face_masks.size(); ++face) {
            if (!faces.test(face)) {
                continue;
            }
            size_t size = (rows & candidates[face]).count();
            if (!size) {
                return true;
            }
            if (size < best) {
                best = size;
                branch = static_cast<int>(face);
                if (best == 1) {
                    break;
                }
            }
        }
        for (int row : incidence.at(branch)) {
            if (rows.test(row)) {
                selected.push_back(row);
                bool complete = visit(rows & ~conflicts[row], faces & ~covered[row]);
                selected.pop_back();
                if (!complete) {
                    return false;
                }
            }
        }
        return true;
    }

    bool run() {
        Rows rows;
        Faces faces;
        for (size_t row = 0; row < block_masks.size(); ++row) {
            rows.set(row);
        }
        for (size_t face = 0; face < face_masks.size(); ++face) {
            faces.set(face);
        }
        return visit(rows, faces);
    }
};

int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) {
        return 2;
    }
    std::ifstream in(argv[1]);
    const std::string selector = argv[2];
    const auto limit = argc >= 4 ? std::stoull(argv[3]) : std::numeric_limits<uint64_t>::max();
    const bool labeled = argc == 5 && std::string(argv[4]) == "--write-labeled";
    const bool write = labeled || (argc == 5 && std::string(argv[4]) == "--write");
    bool matched = false;
    for (std::string line; std::getline(in, line);) {
        std::istringstream record(line);
        std::string label;
        record >> label;
        if (selector != "*" && label != selector && !label.starts_with(selector + '-')) {
            continue;
        }
        matched = true;
        std::vector<int> leave;
        for (int mask; record >> mask;) {
            leave.push_back(mask);
        }
        std::sort(leave.begin(), leave.end());
        if ((leave.size() != 20 && leave.size() != 24 && leave.size() != 28) ||
            std::adjacent_find(leave.begin(), leave.end()) != leave.end() ||
            std::any_of(leave.begin(), leave.end(), [](int mask) {
                return mask < 0 || mask >= MaskLimit || std::popcount(static_cast<unsigned>(mask)) != 3;
            })) {
            return 2;
        }
        Search search(leave, limit, write);
        if (labeled) std::cout << label << '\n';
        const bool complete = search.run();
        std::cerr << label << ' ' << search.block_masks.size() << ' '
                  << search.solutions << ' ' << search.nodes << ' '
                  << (complete ? "complete" : "bounded") << std::endl;
    }
    return matched ? 0 : 2;
}
