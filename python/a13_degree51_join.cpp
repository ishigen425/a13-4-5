// Exact off-root clique search through a second point of degree 48 or 49.
// Build with GNU g++ -O3 -std=c++17. See a13_degree51_join.py for input.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <vector>

constexpr unsigned rooms = 256;
constexpr unsigned points = 12;
using Bits = std::bitset<rooms>;
using Degrees = std::array<int, points>;
using PairDegrees = std::array<std::array<int, points>, points>;

struct Family {
    std::vector<unsigned> blocks;
    std::vector<Bits> compatible;
    std::array<Bits, points> at_point;
    std::array<std::array<Bits,points>,points> at_pair;
    Bits entire() const {
        Bits mask;
        for (unsigned i=0;i<blocks.size();++i) mask.set(i);
        return mask;
    }
    void initialize() {
        compatible.assign(blocks.size(), {});
        for (unsigned i=0;i<blocks.size();++i) {
            for (unsigned j=0;j<blocks.size();++j)
                if (i!=j && __builtin_popcount(blocks[i]&blocks[j])<4)
                    compatible[i].set(j);
            for (unsigned a=0;a<points;++a) if (blocks[i]>>a&1) {
                at_point[a].set(i);
                for (unsigned b=a+1;b<points;++b) if (blocks[i]>>b&1)
                    at_pair[a][b].set(i);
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
    Degrees degree{};
    PairDegrees used{}, limit{};
    int target_arm, target_tail, minimum_degree;
    uint64_t arm_nodes=0, tail_nodes=0, checked_arms=0;
    uint64_t expansions=0, expansion_limit=0;
    std::vector<unsigned> chosen_arm, chosen_tail;
    bool finished=true;

    bool fuel() {
        ++expansions;
        if (expansions>expansion_limit) finished=false;
        return finished;
    }

    Bits reduce_tail(Bits pool, unsigned block) const {
        for(unsigned a=0;a<points;++a) if (block>>a&1) {
            if (degree[a]==32) pool &= ~tail.at_point[a];
            for(unsigned b=a+1;b<points;++b) if ((block>>b&1) && used[a][b]==limit[a][b])
                pool &= ~tail.at_pair[a][b];
        }
        return pool;
    }

    bool take(unsigned block) {
        for(unsigned a=0;a<points;++a) if (block>>a&1) {
            if (degree[a]>=32) return false;
            for(unsigned b=a+1;b<points;++b)
                if ((block>>b&1) && used[a][b]>=limit[a][b]) return false;
        }
        for(unsigned a=0;a<points;++a) if (block>>a&1) {
            ++degree[a];
            for(unsigned b=a+1;b<points;++b) if (block>>b&1) ++used[a][b];
        }
        return true;
    }

    void undo(unsigned block) {
        for(unsigned a=0;a<points;++a) if (block>>a&1) {
            --degree[a];
            for(unsigned b=a+1;b<points;++b) if (block>>b&1) --used[a][b];
        }
    }

    bool tail_search(Bits pool, int left) {
        ++tail_nodes;
        if (!fuel()) return false;
        for(unsigned a=0;a<points;++a) {
            const int missing=minimum_degree-degree[a];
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
            if(take(block)) {
                chosen_tail.push_back(block);
                if (tail_search(reduce_tail(pool & tail.compatible[i],block),left-1))return true;
                chosen_tail.pop_back();
                undo(block);
                if(!finished)return false;
            }
            pool.reset(i);
        }
        return false;
    }

    // The remaining tail pool is monotone under arm selection.
    bool arm_search(Bits pool, Bits other, int left) {
        ++arm_nodes;
        if (!fuel()) return false;
        if (other.count()<static_cast<unsigned>(target_tail)) return false;
        if (left<=8 && Coloring(other,tail).colors<target_tail) return false;
        if(left==0) {
            ++checked_arms;
            return tail_search(other,target_tail);
        }
        if(pool.count()<static_cast<unsigned>(left))return false;
        const Coloring coloring(pool,arm);
        for(int j=coloring.size-1;j>=0&&coloring.bound[j]>=left;--j) {
            const unsigned i=coloring.order[j];
            const unsigned word=arm.blocks[i];
            if(take(word)){
                chosen_arm.push_back(word);
                if (arm_search(pool & arm.compatible[i], reduce_tail(other & tail_after[i],word),left-1)) return true;
                chosen_arm.pop_back();
                undo(word);
                if (!finished) return false;
            }
            pool.reset(i);
        }
        return false;
    }

    Join(unsigned q, int total, int arm_size, uint64_t bound)
        : distinguished(q), target_arm(arm_size), target_tail(total - 51 - arm_size),
          minimum_degree(total - 96), expansion_limit(bound) {}

    bool read() {
        unsigned n, word;
        if (!(std::cin >> n) || n != 384) return false;
        for (unsigned a=0;a<points;++a) for(unsigned b=a+1;b<points;++b)
            if (!(std::cin >> limit[a][b]) || limit[a][b] < 12 || limit[a][b] > 13)
                return false;
        std::set<unsigned> seen;
        for(unsigned i=0;i<n;++i){
            if (!(std::cin >> word) || word >= (1u << points)
                || __builtin_popcount(word) != 5 || !seen.insert(word).second) return false;
            if(word>>distinguished&1)arm.blocks.push_back(word);
            else tail.blocks.push_back(word);
        }
        if (arm.blocks.size() != 160 || tail.blocks.size() != 224) return false;
        arm.initialize();
        tail.initialize();
        for(unsigned word:arm.blocks){
            Bits keep;
            for(unsigned j=0;j<tail.blocks.size();++j)
                if(__builtin_popcount(word&tail.blocks[j])<4)keep.set(j);
            tail_after.push_back(keep);
        }
        return true;
    }

    void search() {
        const bool sat=arm_search(arm.entire(),tail.entire(),target_arm);
        std::cout<<"root "<<distinguished<<" "<<(sat?"SAT":finished?"UNSAT":"UNKNOWN")
                 << " arms "<<arm_nodes<<" cores "<<checked_arms<<" tail "<<tail_nodes<<std::endl;
        if(sat) {
            for(unsigned word:chosen_arm)std::cout<<word<<'\n';
            for(unsigned word:chosen_tail)std::cout<<word<<'\n';
        }
    }
};

int main(int argc,char** argv) {
    if (argc < 3 || argc > 5) {
        std::cerr << "expected POINT SIZE [NODE_LIMIT [ARM_SIZE]]\n";
        return 2;
    }
    const unsigned point = std::stoul(argv[1]);
    const int size = std::stoi(argv[2]);
    const uint64_t budget = argc >= 4 ? std::stoull(argv[3]) : std::numeric_limits<uint64_t>::max();
    const int arm_size = argc == 5 ? std::stoi(argv[4]) : 32;
    if (point >= points || size < 124 || size > 127 || (arm_size != 31 && arm_size != 32)) return 2;
    Join join(point, size, arm_size, budget);
    if (!join.read()) {
        std::cerr << "invalid normalized link input\n";
        return 2;
    }
    join.search();
}
