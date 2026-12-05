// Extend a fixed degree-49 link, with its distinguished old point of degree 48.
// The input contains the admissible old pentads and maximality obligations.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>

constexpr unsigned rooms = 256;
constexpr unsigned points = 12;
constexpr unsigned pairs = points * points;
using Bits = std::bitset<rooms>;
using Degrees = std::array<int, points>;
using PairDegrees = std::array<int, pairs>;

struct Incidence {
    std::array<unsigned, 5> points;
    std::array<unsigned, 10> pairs;
};

struct Family {
    std::vector<unsigned> blocks;
    std::vector<Bits> compatible;
    std::vector<Incidence> incidences;
    std::array<Bits, points> at_point;
    std::array<Bits, pairs> at_pair;
    Bits entire() const {
        Bits mask;
        for (unsigned i=0;i<blocks.size();++i) mask.set(i);
        return mask;
    }
    void initialize() {
        compatible.assign(blocks.size(), {});
        incidences.resize(blocks.size());
        for (unsigned i=0;i<blocks.size();++i) {
            for (unsigned j=0;j<blocks.size();++j)
                if (i!=j && __builtin_popcount(blocks[i]&blocks[j])<4)
                    compatible[i].set(j);
            auto& incidence = incidences[i];
            unsigned point_count = 0, pair_count = 0;
            for (unsigned a=0;a<points;++a) if (blocks[i]>>a&1) {
                at_point[a].set(i);
                incidence.points[point_count++] = a;
                for (unsigned b=a+1;b<points;++b) if (blocks[i]>>b&1) {
                    const unsigned pair = a * points + b;
                    at_pair[pair].set(i);
                    incidence.pairs[pair_count++] = pair;
                }
            }
        }
    }
};

// Greedy proper coloring of the compatibility graph. Each prefix in
// order can contain a clique of size at most the corresponding bound.
struct Coloring {
    std::array<int, rooms> order, bound;
    int size=0, colors=0;
    Coloring(Bits active, const Family& family) {
        while (active.any()) {
            ++colors;
            Bits group=active;
            while (group.any()) {
                unsigned i=group._Find_first();
                order[size]=i;
                bound[size++]=colors;
                active.reset(i);
                group &= active & ~family.compatible[i];
            }
        }
    }
};

struct Join {
    struct RequiredFace {
        Bits in_arm, in_tail;
    };

    Family arm, tail;
    std::vector<Bits> tail_after;
    unsigned distinguished=0;
    int target_size;
    Degrees degree{}, upper{}, lower{};
    PairDegrees used{}, limit{};
    int target_arm = 0, target_tail = 0;
    Degrees arm_pair_min{}, arm_pair_max{};
    Degrees arm_pair_at14{}, arm_pair_at17{};
    unsigned earlier_points = 0;
    int remaining_deficit = 0;
    std::vector<Bits> domination, dominators;
    Bits undominated;
    std::vector<RequiredFace> required;
    std::vector<uint64_t> arm_covers, tail_covers;
    bool use_maximality, use_pair_exclusions;
    uint64_t arm_nodes=0, tail_nodes=0, checked_arms=0;
    uint64_t expansions=0, expansion_limit=0;
    std::vector<unsigned> chosen_arm, chosen_tail;
    bool finished=true;

    bool fuel() {
        ++expansions;
        if (expansions>expansion_limit) finished=false;
        return finished;
    }

    Bits reduce_tail(Bits pool, const Incidence& incidence) const {
        for (unsigned point : incidence.points)
            if (degree[point] == upper[point]) pool &= ~tail.at_point[point];
        for (unsigned pair : incidence.pairs)
            if (used[pair] == limit[pair]) pool &= ~tail.at_pair[pair];
        return pool;
    }

    bool take(const Incidence& incidence) {
        for (unsigned point : incidence.points)
            if (degree[point] >= upper[point]) return false;
        for (unsigned pair : incidence.pairs)
            if (used[pair] >= limit[pair]) return false;
        for (unsigned point : incidence.points) ++degree[point];
        for (unsigned pair : incidence.pairs) ++used[pair];
        return true;
    }

    void undo(const Incidence& incidence) {
        for (unsigned point : incidence.points) --degree[point];
        for (unsigned pair : incidence.pairs) --used[pair];
    }

    bool take_arm(const Incidence& incidence) {
        // Each arm block contains the distinguished point, so degree[p] is
        // also its arm pair degree with that point. An arm alone has degree
        // at most 13 at each other point and pair degree at most 4 off q.
        for (unsigned point : incidence.points)
            if (point != distinguished && degree[point] >= arm_pair_max[point]) return false;
        for (unsigned point : incidence.points) ++degree[point];
        return true;
    }

    bool tail_search(Bits pool, int left, uint64_t uncovered) {
        ++tail_nodes;
        if (!fuel()) return false;
        int slots = 0;
        for(unsigned a=0;a<points;++a) {
            const int missing=lower[a]-degree[a];
            if (missing>left) return false;
            if (target_size == 124 || missing > 0) {
                const int available = static_cast<int>((pool & tail.at_point[a]).count());
                if (available < missing) return false;
                slots += std::min({left, upper[a] - degree[a], available});
            }
        }
        if (target_size == 124 && slots < 5 * left) return false;
        for (uint64_t faces = uncovered; faces; faces &= faces - 1)
            if ((pool & required[__builtin_ctzll(faces)].in_tail).none()) return false;
        if (left==0) return uncovered==0;
        if(pool.count()<static_cast<unsigned>(left)) return false;
        const Coloring coloring(pool,tail);
        if (coloring.colors<left) return false;
        for(int j=coloring.size-1;j>=0&&coloring.bound[j]>=left;--j) {
            const unsigned i=coloring.order[j];
            const unsigned block=tail.blocks[i];
            const auto& incidence = tail.incidences[i];
            if(take(incidence)) {
                chosen_tail.push_back(block);
                if (tail_search(reduce_tail(pool & tail.compatible[i],incidence),
                                left-1,uncovered & ~tail_covers[i]))return true;
                chosen_tail.pop_back();
                undo(incidence);
                if(!finished)return false;
            }
            pool.reset(i);
        }
        return false;
    }

    bool extend_arm(unsigned i, Bits pool, Bits other, Bits missing, int left, uint64_t uncovered) {
        const auto& incidence = arm.incidences[i];
        if (!take_arm(incidence)) return false;
        chosen_arm.push_back(i);
        Bits next = pool & arm.compatible[i];
        if (target_size == 124) {
            for (unsigned point : incidence.points)
                if (point != distinguished && degree[point] == arm_pair_max[point])
                    next &= ~arm.at_point[point];
        }
        if (arm_search(next, other & tail_after[i],
                       missing & ~domination[i], left - 1, uncovered & ~arm_covers[i])) return true;
        chosen_arm.pop_back();
        for (unsigned point : incidence.points) --degree[point];
        return false;
    }

    // The remaining tail pool is monotone under arm selection.
    bool arm_search(Bits pool, Bits other, Bits missing, int left, uint64_t uncovered) {
        ++arm_nodes;
        if (!fuel()) return false;
        if (other.count()<static_cast<unsigned>(target_tail)) return false;
        if (left<=8 && Coloring(other,tail).colors<target_tail) return false;
        Bits forced;
        std::size_t fewest = 5;
        for (uint64_t faces = uncovered; faces; faces &= faces - 1) {
            const auto& face = required[__builtin_ctzll(faces)];
            if ((other & face.in_tail).any()) continue;
            const Bits options = pool & face.in_arm;
            if (options.none() || left == 0) return false;
            if (options.count() < fewest) {
                forced = options;
                fewest = options.count();
            }
        }
        if (left <= 12) {
            int pair_slots = 0;
            int possible17 = target_arm == 31 ? 1 : 0;
            int forced_low = 0;
            for (unsigned p = 0; p < points; ++p) {
                if (p == distinguished) continue;
                const int need = arm_pair_min[p] - degree[p];
                const int available = static_cast<int>((pool & arm.at_point[p]).count());
                const int can_take = std::min(left, available);
                if (need > can_take) return false;
                const int bounded = std::min(arm_pair_max[p] - degree[p], can_take);
                pair_slots += bounded;
                if (use_pair_exclusions) {
                    possible17 += degree[p] + bounded >= arm_pair_at17[p];
                    forced_low += !(earlier_points >> p & 1) && degree[p] + bounded < arm_pair_at14[p];
                }
                const int missing_point = lower[p] - degree[p] - can_take;
                if (missing_point > 0 && (other & tail.at_point[p]).count() < static_cast<unsigned>(missing_point))
                    return false;
            }
            if (target_size == 124 && pair_slots < 4 * left) return false;
            if (use_pair_exclusions && (possible17 < 2 || forced_low > remaining_deficit)) return false;
        }
        if (left <= 10) {
            for (auto i = missing._Find_first(); i < rooms; i = missing._Find_next(i))
                if ((pool & dominators[i]).none()) return false;
        }
        if(left==0) {
            if (missing.any()) return false;
            ++checked_arms;
            for (unsigned i : chosen_arm)
                for (unsigned pair : arm.incidences[i].pairs) ++used[pair];
            const Degrees original_upper = upper;
            if (use_pair_exclusions) {
                for (unsigned p = 0; p < points; ++p)
                    if (p != distinguished && !(earlier_points >> p & 1) && degree[p] < arm_pair_at14[p])
                        --upper[p];
            }
            const bool sat = tail_search(other, target_tail, uncovered);
            upper = original_upper;
            used.fill(0);
            return sat;
        }
        if(pool.count()<static_cast<unsigned>(left))return false;
        const Coloring coloring(pool,arm);
        if (coloring.colors < left) return false;
        if (forced.any()) {
            // Each continuation selects exactly one block containing this four-face.
            for (auto i = forced._Find_first(); i < rooms; i = forced._Find_next(i)) {
                if (extend_arm(i, pool, other, missing, left, uncovered)) return true;
                if (!finished) return false;
            }
            return false;
        }
        for(int j=coloring.size-1;j>=0&&coloring.bound[j]>=left;--j) {
            const unsigned i=coloring.order[j];
            if (extend_arm(i, pool, other, missing, left, uncovered)) return true;
            if (!finished) return false;
            pool.reset(i);
        }
        return false;
    }

    Join(unsigned q, uint64_t bound, bool maximal, int size, bool pair_exclusions)
        : distinguished(q), target_size(size), use_maximality(maximal), use_pair_exclusions(pair_exclusions),
          expansion_limit(bound) {}

    bool read() {
        unsigned n, word;
        if (!(std::cin >> n) || n != 400) return false;
        for (unsigned a = 0; a < points; ++a) {
            if (!(std::cin >> upper[a]) || (upper[a] < 31 || upper[a] > 34)) return false;
            lower[a] = upper[a] - (target_size == 124 ? 3 : 0);
        }
        target_arm = upper[distinguished];
        target_tail = target_size - 49 - target_arm;
        for (unsigned a=0;a<points;++a) for(unsigned b=a+1;b<points;++b)
            if (!(std::cin >> limit[a*points+b]) || limit[a*points+b] < 12 || limit[a*points+b] > 13)
                return false;
        int pair_capacity = 0;
        for (unsigned p = 0; p < points; ++p)
            if (p != distinguished) pair_capacity += limit[std::min(p,distinguished)*points+std::max(p,distinguished)];
        for (unsigned p = 0; p < points; ++p) {
            if (p == distinguished) continue;
            arm_pair_max[p] = limit[std::min(p,distinguished)*points+std::max(p,distinguished)];
            arm_pair_min[p] = 4 * target_arm - pair_capacity + arm_pair_max[p];
        }
        std::set<unsigned> seen;
        for(unsigned i=0;i<n;++i){
            if (!(std::cin >> word) || word >= (1u << points)
                || __builtin_popcount(word) != 5 || !seen.insert(word).second) return false;
            if(word>>distinguished&1)arm.blocks.push_back(word);
            else tail.blocks.push_back(word);
        }
        if (arm.blocks.size() != static_cast<unsigned>(7 * target_arm - 55) || arm.blocks.size() + tail.blocks.size() != 400) return false;
        arm.initialize();
        tail.initialize();
        for(unsigned word:arm.blocks){
            Bits keep;
            for(unsigned j=0;j<tail.blocks.size();++j)
                if(__builtin_popcount(word&tail.blocks[j])<4)keep.set(j);
            tail_after.push_back(keep);
        }
        unsigned extension = 0;
        const unsigned ordinary_extensions = 194 + 8 * (target_arm - 31);
        if (!(std::cin >> extension) || extension < ordinary_extensions || extension > rooms ||
            (target_size == 125 && extension != ordinary_extensions)) return false;
        domination.resize(arm.blocks.size());
        dominators.resize(extension);
        for (unsigned i = 0; i < extension; ++i) {
            if (!(std::cin >> word) || word >= (1u << (points + (target_size == 124))) ||
                __builtin_popcount(word) != 5 || !(word >> distinguished & 1)) return false;
            if (use_maximality) undominated.set(i);
            for (unsigned j = 0; j < arm.blocks.size(); ++j) {
                if (__builtin_popcount(arm.blocks[j] & word) >= 4) {
                    domination[j].set(i);
                    dominators[i].set(j);
                }
            }
        }
        arm_covers.resize(arm.blocks.size());
        tail_covers.resize(tail.blocks.size());
        if (target_size == 124) {
            for (unsigned p = 0; p < points; ++p) {
                int minimum;
                if (!(std::cin >> minimum) || (p == distinguished ? minimum != 0 : (minimum < 8 || minimum > 13)))
                    return false;
                arm_pair_min[p] = std::max(arm_pair_min[p], minimum);
                arm_pair_at14[p] = minimum + 1;
                arm_pair_at17[p] = minimum + 4;
            }
            unsigned count;
            if (!(std::cin >> count) || count >= 64) return false;
            required.resize(count);
            for (unsigned face = 0; face < count; ++face) {
                if (!(std::cin >> word) || word >= (1u << points) || __builtin_popcount(word) != 4)
                    return false;
                const uint64_t bit = uint64_t{1} << face;
                for (unsigned i = 0; i < arm.blocks.size(); ++i) if ((arm.blocks[i] & word) == word) {
                    required[face].in_arm.set(i);
                    arm_covers[i] |= bit;
                }
                for (unsigned i = 0; i < tail.blocks.size(); ++i) if ((tail.blocks[i] & word) == word) {
                    required[face].in_tail.set(i);
                    tail_covers[i] |= bit;
                }
            }
            if (!(std::cin >> earlier_points) || earlier_points >= (1u << points) || (earlier_points >> distinguished & 1))
                return false;
            remaining_deficit = 5 - __builtin_popcount(earlier_points);
            if (remaining_deficit < 0) return false;
            for (unsigned p = 0; p < points; ++p) {
                upper[p] -= earlier_points >> p & 1;
                lower[p] = std::max(lower[p], upper[p] - remaining_deficit);
            }
        }
        return true;
    }

    void search() {
        const auto uncovered = (uint64_t{1} << required.size()) - 1;
        const bool sat=arm_search(arm.entire(),tail.entire(),undominated,target_arm,uncovered);
        std::cout<<"root "<<distinguished<<" "<<(sat?"SAT":finished?"UNSAT":"UNKNOWN")
                 << " arms "<<arm_nodes<<" cores "<<checked_arms<<" tail "<<tail_nodes<<std::endl;
        if(sat) {
            for(unsigned i:chosen_arm)std::cout<<arm.blocks[i]<<'\n';
            for(unsigned word:chosen_tail)std::cout<<word<<'\n';
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 4 || argc > 6) return 2;
    const unsigned point = std::stoul(argv[1]);
    const uint64_t budget = std::stoull(argv[2]);
    const bool maximal = std::stoi(argv[3]) != 0;
    const int size = argc >= 5 ? std::stoi(argv[4]) : 125;
    const bool pair_exclusions = argc == 6 && std::stoi(argv[5]) != 0;
    if (point >= points || (size != 124 && size != 125) || (pair_exclusions && size != 124)) return 2;
    Join join(point, budget, maximal, size, pair_exclusions);
    if (!join.read()) {
        std::cerr << "invalid normalized link input\n";
        return 2;
    }
    join.search();
}
