// Exact rooted searches at sizes 124, 125 and 127 with a degree-50 point fixed.
// The input contains the permitted old pentads and the maximality obligations.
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
constexpr unsigned pair_slots = points * points;
using Bits = std::bitset<rooms>;
using Degrees = std::array<int, points>;
using PairDegrees = std::array<int, pair_slots>;

constexpr unsigned pair_index(unsigned a, unsigned b) {
    return a * points + b;
}

struct Incidence {
    std::array<unsigned, 5> points;
    std::array<unsigned, 10> pairs;
};

struct Family {
    std::vector<unsigned> blocks;
    std::vector<Bits> compatible;
    std::vector<Incidence> incidences;
    std::array<Bits, points> at_point;
    std::array<Bits, pair_slots> at_pair;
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
            unsigned point_count = 0, pair_count = 0;
            for (unsigned a=0;a<points;++a) if (blocks[i]>>a&1) {
                at_point[a].set(i);
                incidences[i].points[point_count++] = a;
                for (unsigned b=a+1;b<points;++b) if (blocks[i]>>b&1) {
                    unsigned pair = pair_index(a, b);
                    at_pair[pair].set(i);
                    incidences[i].pairs[pair_count++] = pair;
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
    Family arm, tail;
    std::vector<Bits> tail_after;
    unsigned distinguished=0;
    Degrees degree{}, upper{}, lower{}, arm_min{}, arm_max{};
    PairDegrees used{}, limit{};
    int target_arm, target_tail, target_size;
    std::vector<Bits> domination, dominators;
    Bits undominated;
    bool use_maximality;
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

    bool tail_search(Bits pool, int left) {
        ++tail_nodes;
        if (!fuel()) return false;
        for(unsigned a=0;a<points;++a) {
            const int missing=lower[a]-degree[a];
            if (missing>left) return false;
            if (missing>0 && (pool&tail.at_point[a]).count()<static_cast<unsigned>(missing)) return false;
        }
        if (left==0) return true;
        if(pool.count()<static_cast<unsigned>(left)) return false;
        const Coloring coloring(pool,tail);
        if (coloring.colors<left) return false;
        for(int j=coloring.size-1;j>=0&&coloring.bound[j]>=left;--j) {
            const unsigned i=coloring.order[j];
            const unsigned block=tail.blocks[i];
            const auto& incidence = tail.incidences[i];
            if(take(incidence)) {
                chosen_tail.push_back(block);
                if (tail_search(reduce_tail(pool & tail.compatible[i],incidence),left-1))return true;
                chosen_tail.pop_back();
                undo(incidence);
                if(!finished)return false;
            }
            pool.reset(i);
        }
        return false;
    }

    Bits reduce_arm(Bits pool, const Incidence& incidence) const {
        if (target_size==124) {
            for (unsigned x : incidence.points)
                if (x!=distinguished && degree[x]==arm_max[x])
                    pool &= ~arm.at_point[x];
        }
        return pool;
    }

    // The remaining tail pool is monotone under arm selection.
    bool arm_search(Bits pool, Bits other, Bits missing, int left) {
        ++arm_nodes;
        if (!fuel()) return false;
        if (other.count()<static_cast<unsigned>(target_tail)) return false;
        if (left<=8 && Coloring(other,tail).colors<target_tail) return false;
        if (target_size==124 && left<=10) {
            int capacity=0;
            for (unsigned x=0; x<points; ++x) if (x!=distinguished) {
                const int available=static_cast<int>((pool & arm.at_point[x]).count());
                const int possible=std::min({left, available, arm_max[x]-degree[x]});
                if (degree[x]+possible<arm_min[x]) return false;
                capacity+=possible;
            }
            if (capacity<4*left) return false;
        }
        Bits pivot;
        std::size_t fewest=3;
        if (left <= 10) {
            for (auto i = missing._Find_first(); i < rooms; i = missing._Find_next(i)) {
                const Bits options=pool & dominators[i];
                if (options.none()) return false;
                if (target_size==124 && options.count()<fewest) {
                    pivot=options;
                    fewest=options.count();
                }
            }
        }
        if(left==0) {
            if (missing.any()) return false;
            ++checked_arms;
            return tail_search(other,target_tail);
        }
        if(pool.count()<static_cast<unsigned>(left))return false;
        const Coloring coloring(pool,arm);
        if (coloring.colors<left) return false;
        if (pivot.any()) {
            for (auto i=pivot._Find_first(); i<rooms; i=pivot._Find_next(i)) {
                const unsigned word=arm.blocks[i];
                const auto& incidence = arm.incidences[i];
                if (take(incidence)) {
                    chosen_arm.push_back(word);
                    if (arm_search(reduce_arm(pool & arm.compatible[i],incidence),
                                   reduce_tail(other & tail_after[i],incidence),
                                   missing & ~domination[i],left-1)) return true;
                    chosen_arm.pop_back();
                    undo(incidence);
                    if (!finished) return false;
                }
                pool.reset(i);
            }
            return false;
        }
        for(int j=coloring.size-1;j>=0&&coloring.bound[j]>=left;--j) {
            const unsigned i=coloring.order[j];
            const unsigned word=arm.blocks[i];
            const auto& incidence = arm.incidences[i];
            if(take(incidence)){
                chosen_arm.push_back(word);
                if (arm_search(reduce_arm(pool & arm.compatible[i],incidence),
                               reduce_tail(other & tail_after[i],incidence),
                               missing & ~domination[i],left-1)) return true;
                chosen_arm.pop_back();
                undo(incidence);
                if (!finished) return false;
            }
            pool.reset(i);
        }
        return false;
    }

    Join(unsigned q, uint64_t bound, bool maximal, int size)
        : distinguished(q), target_arm(size == 127 ? 33 : 32),
          target_tail(size - 50 - target_arm), target_size(size), use_maximality(maximal),
          expansion_limit(bound) {}

    bool read() {
        unsigned n, word;
        if (!(std::cin >> n) || n != 392) return false;
        for (auto& cap : upper) if (!(std::cin >> cap)) return false;
        if (target_size==124) {
            target_arm=upper[distinguished];
            if (target_arm!=31 && target_arm!=32) return false;
            target_tail=target_size-50-target_arm;
        }
        const bool regular124=target_size==124 && target_arm==31;
        for (unsigned a=0; a<points; ++a) {
            if (upper[a]!=target_arm && (regular124 || upper[a]!=target_arm-1)) return false;
            lower[a]=upper[a]-(target_size==124 ? (regular124 ? 2 : 3) : 1);
        }
        if (upper[distinguished] != target_arm) return false;
        for (unsigned a=0;a<points;++a) for(unsigned b=a+1;b<points;++b) {
            auto& pair_limit = limit[pair_index(a, b)];
            if (!(std::cin >> pair_limit) || pair_limit < 12 || pair_limit > 13)
                return false;
        }
        std::set<unsigned> seen;
        for(unsigned i=0;i<n;++i){
            if (!(std::cin >> word) || word >= (1u << points)
                || __builtin_popcount(word) != 5 || !seen.insert(word).second) return false;
            if(word>>distinguished&1)arm.blocks.push_back(word);
            else tail.blocks.push_back(word);
        }
        if (arm.blocks.size()!=(regular124 ? 161 : 168) ||
            tail.blocks.size()!=(regular124 ? 231 : 224)) return false;
        arm.initialize();
        tail.initialize();
        for(unsigned word:arm.blocks){
            Bits keep;
            for(unsigned j=0;j<tail.blocks.size();++j)
                if(__builtin_popcount(word&tail.blocks[j])<4)keep.set(j);
            tail_after.push_back(keep);
        }
        unsigned extension = 0;
        if (!(std::cin >> extension) || extension>rooms ||
            (target_size==124 ? extension<(regular124 ? 194 : 202) : extension!=202)) return false;
        domination.resize(arm.blocks.size());
        dominators.resize(extension);
        for (unsigned i = 0; i < extension; ++i) {
            if (!(std::cin >> word) || word >= (1u << (points+(target_size==124))) ||
                __builtin_popcount(word)!=5 || !(word>>distinguished&1)) return false;
            if (use_maximality) undominated.set(i);
            for (unsigned j = 0; j < arm.blocks.size(); ++j) {
                if (__builtin_popcount(arm.blocks[j] & word) >= 4) {
                    domination[j].set(i);
                    dominators[i].set(j);
                }
            }
        }
        if (target_size==124) {
            for (unsigned x=0; x<points; ++x) {
                if (!(std::cin>>arm_min[x]) ||
                    (x==distinguished ? arm_min[x]!=0 : (arm_min[x]<8 || arm_min[x]>10))) return false;
                if (x!=distinguished)
                    arm_max[x] = limit[pair_index(std::min(x, distinguished), std::max(x, distinguished))];
            }
        }
        return true;
    }

    void search() {
        const bool sat=arm_search(arm.entire(),tail.entire(),undominated,target_arm);
        std::cout<<"root "<<distinguished<<" "<<(sat?"SAT":finished?"UNSAT":"UNKNOWN")
                 << " arms "<<arm_nodes<<" cores "<<checked_arms<<" tail "<<tail_nodes<<std::endl;
        if(sat) {
            for(unsigned word:chosen_arm)std::cout<<word<<'\n';
            for(unsigned word:chosen_tail)std::cout<<word<<'\n';
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 2;
    const unsigned point = std::stoul(argv[1]);
    const uint64_t budget = std::stoull(argv[2]);
    const bool maximal = std::stoi(argv[3]) != 0;
    const int size = argc == 5 ? std::stoi(argv[4]) : 127;
    if (point>=points || (size!=124 && size!=125 && size!=127)) return 2;
    Join join(point, budget, maximal, size);
    if (!join.read()) {
        std::cerr << "invalid normalized link input\n";
        return 2;
    }
    join.search();
}
