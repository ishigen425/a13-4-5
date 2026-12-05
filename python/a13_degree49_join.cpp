// Join two links of degrees 48 or 49 and exactly test the remaining old words.
#define A13_LINK_JOIN_LIBRARY
#include "a13_high_link_join.cpp"
#include "a13_degree48_projection.hpp"

#include <limits>
#include <optional>
#include <tuple>

using Deg = std::array<int, N>;
using PairCount = std::array<std::array<int, N>, N>;

std::array<Core, QUADS> excluded_by{};
struct Word {
    int mask;
    std::vector<int> points;
    std::vector<std::pair<int,int>> pairs;
};
std::array<Word,PENTADS> words;
std::array<Core,N> at_point;
std::array<std::array<Core,N>,N> at_pair;
std::array<std::array<int,N>,N> pair_index;
using TripleShadow = std::bitset<165>;
std::array<int, MASKS> triple_index;
std::vector<int> triple_masks;

std::vector<int> support(unsigned mask) {
    std::vector<int> result;
    for (unsigned bits=mask;bits;bits&=bits-1) result.push_back(std::countr_zero(bits));
    return result;
}

void setup49() {
    setup();
    int pairs = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j) pair_index[i][j] = pairs++;
    for (int t = 0; t < MASKS; ++t) {
        if (std::popcount(static_cast<unsigned>(t)) != 3) continue;
        triple_index[t] = triple_masks.size();
        triple_masks.push_back(t);
    }
    for (int i=0;i<PENTADS;++i) {
        for (auto q=faces[i]._Find_first();q<QUADS;q=faces[i]._Find_next(q))
            excluded_by[q].set(i);
        words[i].mask = pentads[i];
        words[i].points = support(pentads[i]);
        for (int a: words[i].points) {
            at_point[a].set(i);
            for (int b: words[i].points) if(a<b) {
                at_pair[a][b].set(i);
                words[i].pairs.emplace_back(a,b);
            }
        }
    }
}

struct Arm {
    Quadset used;
    Core allowed;
    Deg degree{};
    PairCount pairs{};
    std::array<uint16_t, N * (N - 1) / 2> odd_pair_neighbors{};
    TripleShadow covered_triples, mandatory_triples;
    Quadset mandatory_quads;

    explicit Arm(const Quadset& quads_used, const TripleSystem* fixed = nullptr,
                 bool find_mandatory = true): used(quads_used) {
        allowed.set();
        for (auto id=used._Find_first();id<QUADS;id=used._Find_next(id)) {
            allowed &= ~excluded_by[id];
            auto P = support(quads[id]);
            for(int a:P) {
                ++degree[a];
                for (int b : P) if (a < b) {
                    ++pairs[a][b];
                    if (fixed) odd_pair_neighbors[pair_index[a][b]] ^= quads[id] ^ (1 << a) ^ (1 << b);
                }
            }
        }
        if (fixed) add_augmentation_requirements(*fixed, find_mandatory);
    }

    // A 1-to-2 replacement at this root would raise its degree unless
    // both proposed ordinary four-faces are blocked by non-root words.
    void add_augmentation_requirements(const TripleSystem& fixed, bool find_mandatory) {
        constexpr int other_root = 1 << N;
        std::array<int, 2 * MASKS> owners{};
        int count = 0;
        const auto add = [&](int q) {
            ++count;
            for (int bits = q; bits; bits &= bits - 1) {
                const int t = q ^ (bits & -bits);
                owners[t] = count;
                if (!(q & other_root)) covered_triples.set(triple_index[t]);
            }
        };
        for (auto id = used._Find_first(); id < QUADS; id = used._Find_next(id)) add(quads[id]);
        if (!find_mandatory) return;
        for (int t : fixed.blocks) add(t | other_root);
        std::array<std::vector<int>, 50> by_owner;
        const auto add_candidate = [&](int q) {
            int only = 0, hits = 0;
            for (int bits = q; bits; bits &= bits - 1) {
                const int owner = owners[q ^ (bits & -bits)];
                if (!owner) continue;
                if (only && owner != only) return;
                only = owner;
                ++hits;
            }
            if (only && hits < 4) by_owner[only].push_back(q);
        };
        for (int q : quads) add_candidate(q);
        for (int t : triple_masks) add_candidate(t | other_root);
        for (const auto& group : by_owner) {
            for (int q : group) {
                const auto compatible = [q](int r) {
                    return std::popcount(static_cast<unsigned>(q & r)) <= 2;
                };
                if (!std::any_of(group.begin(), group.end(), compatible)) continue;
                if (q & other_root) mandatory_triples.set(triple_index[q ^ other_root]);
                else mandatory_quads.set(q_index[q]);
            }
        }
    }
};

struct CountedCompletion {
    Deg lower{}, upper{}, degree{};
    PairCount cap{}, used{};
    std::vector<int> chosen;
    uint64_t nodes=0;
    bool incidence_cut;

    CountedCompletion(const Arm& a, const Arm& b, const TripleSystem& fixed, int size, bool regular,
                      bool strengthen = false): incidence_cut(strengthen) {
        for(int x=0;x<N;++x) {
            const int through = a.degree[x] + b.degree[x] + fixed.signature[x].back();
            lower[x] = (regular && size == 125 ? 48 : size-79)-through;
            upper[x] = (regular ? 48 : 49)-through;
            for (int y=x+1;y<N;++y) {
                cap[x][y] = 17 - a.pairs[x][y] - b.pairs[x][y] - (fixed.third[x][y] >= 0);
                if (strengthen) {
                    // In the old pair link the two disjoint arms supply
                    // forbidden edges of K9, and odd vertices need leave edges.
                    const int id = pair_index[x][y];
                    const unsigned odd_mask = a.odd_pair_neighbors[id] ^ b.odd_pair_neighbors[id];
                    const int unused = 36 - a.pairs[x][y] - b.pairs[x][y] - std::popcount(odd_mask) / 2;
                    cap[x][y] = std::min(cap[x][y], unused / 3);
                }
            }
        }
    }

    bool pair_budget(Core& candidate, int left) {
        if (!incidence_cut) return true;
        Deg rows{};
        int total_pairs = 0, total_points = 0;
        for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j) {
            rows[i] += cap[i][j];
            rows[j] += cap[i][j];
            total_pairs += cap[i][j];
        }
        if (total_pairs < 10 * left) return false;
        for (int i = 0; i < N; ++i) {
            upper[i] = std::min(upper[i], rows[i] / 4);
            if (upper[i] < lower[i]) return false;
            if (!upper[i]) candidate &= ~at_point[i];
            total_points += upper[i];
        }
        return total_points >= 5 * left;
    }

    bool push(int id) {
        for (int p: words[id].points) if(degree[p]>=upper[p]) return false;
        for (auto [p,q]: words[id].pairs) if (used[p][q]>=cap[p][q]) return false;
        for (int p: words[id].points) ++degree[p];
        for (auto [p,q]: words[id].pairs) ++used[p][q];
        return true;
    }
    void pop(int id) {
        for (int p: words[id].points) --degree[p];
        for (auto [p,q]: words[id].pairs) --used[p][q];
    }

    bool visit(Core pool, int left, const Quadset& uncovered = {}) {
        ++nodes;
        if (pool.count() < static_cast<std::size_t>(left)) return false;
        for(int p=0;p<N;++p) {
            const int shortage=lower[p]-degree[p];
            if (shortage>left || (shortage>0 && (pool&at_point[p]).count()<static_cast<std::size_t>(shortage)))
                return false;
        }
        if(left==0) return uncovered.none();
        Core forced;
        std::size_t room = PENTADS + 1;
        for (auto q = uncovered._Find_first(); q < QUADS; q = uncovered._Find_next(q)) {
            const Core choices = pool & excluded_by[q];
            const auto available = choices.count();
            if (!available) return false;
            if (available < room) {
                forced = choices;
                room = available;
            }
        }
        std::array<int,PENTADS> order, bounds;
        Deg group_cover{};
        int size=0, colors=0;
        Core active=pool;
        while(active.any()) {
            ++colors;
            Core group=active;
            int group_points=0;
            while(group.any()) {
                auto id=group._Find_first();
                order[size]=static_cast<int>(id);
                bounds[size++]=colors;
                group_points|=pentads[id];
                active.reset(id);
                group &= active & ~adjacent[id];
            }
            for(unsigned ps=group_points;ps;ps&=ps-1) ++group_cover[std::countr_zero(ps)];
        }
        if (colors < left) return false;
        int available_incidence = 0;
        for (int p = 0; p < N; ++p) {
            if (group_cover[p] < lower[p] - degree[p]) return false;
            if (incidence_cut) available_incidence += std::min({upper[p] - degree[p], group_cover[p], left});
        }
        if (incidence_cut && available_incidence < 5 * left) return false;
        const auto descend = [&](int id) {
            if (!push(id)) return false;
            Core next = pool & adjacent[id];
            for (int p : words[id].points) if (degree[p] == upper[p]) next &= ~at_point[p];
            for (auto [p,q] : words[id].pairs) if (used[p][q] == cap[p][q]) next &= ~at_pair[p][q];
            chosen.push_back(pentads[id]);
            if (visit(next, left - 1, uncovered & ~faces[id])) return true;
            chosen.pop_back();
            pop(id);
            return false;
        };
        if (forced.any()) {
            // Every completion contains exactly one block through this face.
            for (auto id = forced._Find_first(); id < PENTADS; id = forced._Find_next(id))
                if (descend(id)) return true;
            return false;
        }
        for(int j=size-1;j>=0 && bounds[j]>=left;--j) {
            const int id=order[j];
            if (descend(id)) return true;
            pool.reset(id);
        }
        return false;
    }
};

std::size_t load_links(std::vector<LinkClass>& catalogue, const char* path, unsigned link_size,
                       int min_pair, int max_pair, bool second = false) {
    std::ifstream stream(path);
    if (!stream) throw std::runtime_error("cannot open maximal link catalogue");
    std::size_t total=0;
    for(std::string line;std::getline(stream,line);) {
        std::istringstream text(line);
        std::vector<int> blocks;
        for(int b;text>>b;) blocks.push_back(b);
        if (blocks.size()!=link_size) throw std::runtime_error("incorrect number of masks in link");
        std::bitset<4096> covered;
        for(int b:blocks) {
            if(b<=0 || b>=4096 || std::popcount(static_cast<unsigned>(b))!=4)
                throw std::runtime_error("bad link block");
            for(int p:support(b)) {
                int t=b^(1<<p);
                if(covered.test(t)) throw std::runtime_error("repeated linked triple");
                covered.set(t);
            }
        }
        for(int q=0;q<12;++q) {
            std::vector<int> triples;
            Quadset arm;
            for(int b:blocks) {
                const int tail=compress(b,q);
                if(b>>q&1) triples.push_back(tail);
                else arm.set(q_index.at(tail));
            }
            const int pair_degree=static_cast<int>(triples.size());
            if(pair_degree<min_pair || pair_degree>max_pair) continue;
            TripleSystem current(std::move(triples));
            bool added=false;
            for(auto& bucket:catalogue) {
                Isomorphisms names(current,bucket.root,1);
                if(names.result.empty()) continue;
                bucket.add(image(arm,names.result.front()),second);
                added=true;
                break;
            }
            if(!added) {
                catalogue.emplace_back(current);
                catalogue.back().add(arm,second);
            }
        }
        ++total;
    }
    return total;
}

int mixed48(int argc, char** argv, bool forced, bool no_high_pair17) {
    if (argc != 5 && argc != 7 && argc != 9) {
        std::cerr << "expected --mixed48 DEG49_CATALOGUE DEG48_CATALOGUE WITNESS [MIN_PAIR MAX_PAIR [SHARD SHARDS]]\n";
        return 2;
    }
    const int min_pair = argc >= 7 ? std::stoi(argv[5]) : 0;
    const int max_pair = argc >= 7 ? std::stoi(argv[6]) : 17;
    const std::size_t shard = argc == 9 ? std::stoul(argv[7]) : 0;
    const std::size_t shards = argc == 9 ? std::stoul(argv[8]) : 1;
    if (min_pair < 0 || min_pair > max_pair || max_pair > 17 || shard >= shards) return 2;
    if (no_high_pair17 && (min_pair != 16 || max_pair != 16)) return 2;
    std::ofstream out(argv[4]);
    if (!out) return 2;
    setup49();
    std::vector<LinkClass> catalogue;
    const auto first_links = load_links(catalogue, argv[2], 49, min_pair, max_pair);
    const auto second_links = load_links(catalogue, argv[3], 48, min_pair, max_pair, true);
    if (!first_links || !second_links) return 2;
    std::cout << "links " << first_links << ' ' << second_links << std::endl;
    constexpr int target = 124;
    uint64_t pairs = 0, disjoint = 0, nodes = 0, shortfall = 0, skipped_arms = 0;
    std::size_t arm_number = 0;
    for (const auto& row : catalogue) {
        const int need = target - 49 - 48 + static_cast<int>(row.root.blocks.size());
        std::vector<Arm> relatives;
        for (const auto& [key, arm] : row.other_arms) {
            std::set<std::vector<int>> images;
            for (const auto& perm : row.aut) {
                const Quadset moved = image(arm, perm);
                if (images.insert(order_key(moved)).second)
                    relatives.emplace_back(moved, forced ? &row.root : nullptr, false);
            }
        }
        std::cout << "row high " << row.arms.size() << " regular " << row.other_arms.size()
                  << " relative regular " << relatives.size() << std::endl;
        const auto groups = (relatives.size() + 63) / 64;
        std::vector<std::array<uint64_t, QUADS>> blocked;
        if (forced && groups > 1) {
            blocked.resize(groups);
            for (std::size_t j = 0; j < relatives.size(); ++j) {
                const auto& used = relatives[j].used;
                for (auto k = used._Find_first(); k < QUADS; k = used._Find_next(k))
                    blocked[j / 64][k] |= uint64_t{1} << (j % 64);
            }
        }
        int progress = 0;
        for (const auto& [key, words49] : row.arms) {
            if (arm_number++ % shards != shard) continue;
            const Arm first(words49, forced ? &row.root : nullptr);
            Deg high_pair{};
            int deficit_room = 5;
            if (no_high_pair17) {
                for (int i = 0; i < N; ++i) {
                    int together = first.degree[i];
                    for (int t : row.root.blocks) together += t >> i & 1;
                    high_pair[i] = together == 17;
                    deficit_room -= high_pair[i];
                }
                if (deficit_room < 0) {
                    ++skipped_arms;
                    continue;
                }
            }
            pairs += relatives.size();
            const auto try_join = [&](const Arm& second) {
                if ((first.used & second.used).any()) return false;
                ++disjoint;
                if ((first.mandatory_triples & ~second.covered_triples).any()) return false;
                const Quadset required = first.mandatory_quads & ~second.used;
                Core candidate = first.allowed & second.allowed;
                CountedCompletion tail(first, second, row.root, target, true, forced);
                bool impossible = false;
                for (int i = 0; i < N; ++i) {
                    if (no_high_pair17) {
                        tail.upper[i] -= high_pair[i];
                        tail.lower[i] = std::max(tail.lower[i], tail.upper[i] - deficit_room);
                    }
                    if (tail.upper[i] < 0) impossible = true;
                    if (tail.upper[i] == 0) candidate &= ~at_point[i];
                    for (int j = i + 1; j < N; ++j) {
                        tail.cap[i][j] = std::min(12, tail.cap[i][j]);
                        if (tail.cap[i][j] < 0) impossible = true;
                        if (tail.cap[i][j] == 0) candidate &= ~at_pair[i][j];
                    }
                }
                if (impossible || !tail.pair_budget(candidate, need) || candidate.count() < static_cast<size_t>(need)) {
                    ++shortfall;
                    return false;
                }
                if (!tail.visit(candidate, need, required)) {
                    nodes += tail.nodes;
                    return false;
                }
                auto values = tail.chosen;
                for (auto id = first.used._Find_first(); id < QUADS; id = first.used._Find_next(id))
                    values.push_back(quads[id] | (1 << 11));
                for (auto id = second.used._Find_first(); id < QUADS; id = second.used._Find_next(id))
                    values.push_back(quads[id] | (1 << 12));
                for (int t : row.root.blocks) values.push_back(t | (3 << 11));
                assert(values.size() == target);
                std::sort(values.begin(), values.end());
                for (int w : values) out << w << '\n';
                std::cout << "SAT 124" << std::endl;
                return true;
            };
            if (blocked.empty()) {
                for (const Arm& second : relatives)
                    if (try_join(second)) return 0;
            } else {
                const auto last_bits = relatives.size() % 64;
                const auto selected = order_key(first.used);
                for (std::size_t group = 0; group < groups; ++group) {
                    uint64_t pool = std::numeric_limits<uint64_t>::max();
                    if (group + 1 == groups && last_bits) pool = (uint64_t{1} << last_bits) - 1;
                    for (int k : selected) {
                        pool &= ~blocked[group][k];
                        if (!pool) break;
                    }
                    for (; pool; pool &= pool - 1) {
                        const auto j = group * 64 + std::countr_zero(pool);
                        if (try_join(relatives[j])) return 0;
                    }
                }
            }
            if (++progress % 50 == 0)
                std::cout << "completed arms " << progress << " pairs " << pairs
                          << " disjoint " << disjoint << " nodes " << nodes << std::endl;
        }
    }
    if (no_high_pair17) std::cout << "arms excluded by deficit budget " << skipped_arms << '\n';
    std::cout << "UNSAT 124 pairs " << pairs << " disjoint " << disjoint
              << " too few candidates " << shortfall << " tail nodes " << nodes << std::endl;
    return 0;
}

int main(int argc,char** argv){
    const std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "--mixed48" || mode == "--mixed48-forced" || mode == "--mixed48-16-after17")
        return mixed48(argc, argv, mode != "--mixed48", mode == "--mixed48-16-after17");
    const bool projected = mode == "--degree48-projections";
    const bool no_rich_pair17 = mode == "--degree48-16-after17";
    const bool forced = mode == "--degree48-forced" || no_rich_pair17 || projected;
    const bool degree48 = mode == "--degree48" || forced;
    if (projected ? argc != 8 : (argc != 6 && argc != (degree48 ? 8 : 7))) {
        std::cerr << "expected CATALOGUE WORDS SHARD NUM_SHARDS WITNESS [OVERLAP]\n"
                  << "or --degree48[-forced] CATALOGUE SHARD NUM_SHARDS WITNESS [MIN_PAIR MAX_PAIR]\n";
        std::cerr << "or --degree48-16-after17 CATALOGUE SHARD NUM_SHARDS WITNESS\n";
        std::cerr << "or --degree48-projections RICH SHARD NUM_SHARDS WITNESS REGULAR NEAR_REGULAR\n";
        return 2;
    }
    const int target = degree48 ? 124 : std::stoi(argv[2]);
    const int overlap = !degree48 && argc == 7 ? std::stoi(argv[6]) : 0;
    const unsigned link_size = degree48 ? 48 : 49;
    if (target < 124 || target > 127 || overlap < 0 || overlap > 4) return 2;
    if ((target == 125 && overlap > 1) || (target > 125 && overlap != 0)) return 2;
    const std::size_t shard=std::stoul(argv[3]), shards=std::stoul(argv[4]);
    if(shards==0 || shard>=shards) return 2;
    std::ofstream out(argv[5]);
    if(!out) return 2;
    setup49();
    std::vector<LinkClass> catalogue;
    const int default_minimum = target == 127 ? 17 : (target == 126 || degree48 ? 16 : 0);
    const int minimum_pair = projected ? 17 : (degree48 && argc == 8 ? std::stoi(argv[6]) : default_minimum);
    const int maximum_pair = !projected && degree48 && argc == 8 ? std::stoi(argv[7]) : (no_rich_pair17 ? 16 : 17);
    if (minimum_pair < 0 || minimum_pair > maximum_pair || maximum_pair > 17) return 2;
    if (no_rich_pair17 && (minimum_pair != 16 || maximum_pair != 16)) return 2;
    const std::size_t links = load_links(catalogue, argv[degree48 ? 2 : 1], link_size,
                                        minimum_pair, maximum_pair);
    if (!links) return 2;
    std::optional<a13_projection::Catalogue> projections;
    if (projected) {
        projections.emplace();
        projections->load(argv[6], 1, 139);
        projections->load(argv[7], 2, 897);
        projections->load(argv[2], 4, 38686);
        std::cout << "projection index " << projections->size() << std::endl;
    }
    std::cout<<"links "<<links;
    for(const auto& row:catalogue) std::cout<<" arms "<<row.arms.size();
    std::cout<<std::endl;
    uint64_t count_pairs=0, disjoint=0, nodes=0, shortfall=0, profile_exclusions=0, projection_exclusions=0;
    for(const auto& row:catalogue){
        const int need = target - 2 * static_cast<int>(link_size) + overlap +
            static_cast<int>(row.root.blocks.size());
        std::vector<Arm> arms;
        std::vector<Arm> relatives;
        std::vector<std::size_t> starts;
        std::vector<unsigned> first17, relative17;
        std::vector<a13_projection::ArmProjection> arm_projections, relative_projections;
        a13_projection::NeighborRows matching{};
        if (projected) {
            arm_projections.reserve(row.arms.size());
            relative_projections.reserve(row.arms.size() * row.aut.size());
            for (int x = 0; x < N; ++x) for (int y = 0; y < N; ++y) {
                if (x == y) continue;
                const int z = row.root.third[x][y];
                if (z >= 0) matching[x][y] = 1u << z;
            }
        }
        const auto record_projection = [](const Quadset& arm, std::vector<a13_projection::ArmProjection>& values) {
            auto& projection = values.emplace_back();
            for (auto id = arm._Find_first(); id < QUADS; id = arm._Find_next(id))
                projection.add(quads[id]);
        };
        const auto neighbors17 = [&](const Arm& arm) {
            unsigned result = 0;
            for (int p = 0; p < N; ++p)
                if (arm.degree[p] + row.root.signature[p].back() == 17) result |= 1u << p;
            return result;
        };
        for(const auto& [key,arm]:row.arms) {
            arms.emplace_back(arm, forced ? &row.root : nullptr);
            if (no_rich_pair17) first17.push_back(neighbors17(arms.back()));
            if (projected) record_projection(arm, arm_projections);
            starts.push_back(relatives.size());
            std::set<std::vector<int>> used;
            for(const auto& p:row.aut) {
                Quadset moved=image(arm,p);
                if(used.insert(order_key(moved)).second) {
                    relatives.emplace_back(moved, forced ? &row.root : nullptr);
                    if (no_rich_pair17) relative17.push_back(neighbors17(relatives.back()));
                    if (projected) record_projection(moved, relative_projections);
                }
            }
        }
        // Through a disjoint join, drop all images containing any selected
        // quadruple in a group of 64 using one machine word per quadruple.
        const auto groups = (relatives.size() + 63) / 64;
        std::vector<std::array<uint64_t, QUADS>> blocked;
        if (degree48 && groups > 1) {
            blocked.resize(groups);
            for (std::size_t j = 0; j < relatives.size(); ++j) {
                const auto& used = relatives[j].used;
                for (auto k = used._Find_first(); k < QUADS; k = used._Find_next(k))
                    blocked[j / 64][k] |= uint64_t{1} << (j % 64);
            }
        }
        int progress=0;
        for(std::size_t i=shard;i<arms.size();i+=shards) {
            const Arm& A=arms[i];
            count_pairs += relatives.size() - starts[i];
            const auto try_join = [&](std::size_t relative_id) {
                const Arm& B = relatives[relative_id];
                const Quadset shared = A.used & B.used;
                if(shared.count() != static_cast<std::size_t>(overlap)) return false;
                ++disjoint;
                unsigned adjacent_to_rich = 0, forced_low = 0, eligible_near = 0;
                int required_low = 0;
                if (no_rich_pair17) {
                    const unsigned left = first17[i], right = relative17[relative_id];
                    adjacent_to_rich = left | right;
                    eligible_near = left ^ right;
                    for (unsigned bits = eligible_near; bits; bits &= bits - 1) {
                        const int p = std::countr_zero(bits);
                        const auto& other = (left >> p & 1) ? B : A;
                        // A near-regular old point already uses its unique
                        // degree-17 pair on the root that selected it.
                        if (other.degree[p] + row.root.signature[p].back() < 15)
                            eligible_near &= ~(1u << p);
                    }
                    required_low = std::popcount(adjacent_to_rich) - (eligible_near != 0);
                    if (required_low > 4) {
                        ++profile_exclusions;
                        return false;
                    }
                    forced_low = adjacent_to_rich & ~eligible_near;
                }
                if ((A.mandatory_triples & ~B.covered_triples).any() ||
                    (B.mandatory_triples & ~A.covered_triples).any()) return false;
                const Quadset required = (A.mandatory_quads & ~B.used) | (B.mandatory_quads & ~A.used);
                Core candidate=A.allowed&B.allowed;
                if(candidate.count()<static_cast<std::size_t>(need)){++shortfall;return false;}
                if (projected) {
                    unsigned missing = 0, rich = 0, other_types = 0;
                    for (int x = 0; x < N; ++x) {
                        const unsigned possible = projections->possible_classes(
                            arm_projections[i], x, relative_projections[relative_id], x,
                            matching[x], (1u << x) | (1u << N));
                        if (!possible) {
                            forced_low |= 1u << x;
                            if (++missing > 4) {
                                ++projection_exclusions;
                                return false;
                            }
                        } else if (possible & 4) {
                            ++rich;
                        } else {
                            other_types |= possible;
                        }
                    }
                    if (rich + std::popcount(other_types) < 7) {
                        ++projection_exclusions;
                        return false;
                    }
                }
                std::optional<Arm> reduced;
                if (overlap) reduced.emplace(B.used ^ shared);
                CountedCompletion tail(A, reduced ? *reduced : B,row.root,target,
                                       overlap != 0 || degree48, forced);
                if (no_rich_pair17) {
                    const unsigned unique_near = required_low == 4 && std::popcount(eligible_near) == 1
                        ? eligible_near : 0;
                    for (int x = 0; x < N; ++x) {
                        const int within_group = (adjacent_to_rich >> x) & 1;
                        const int fixed_degree = 48 - tail.upper[x];
                        const int lower = 44 + required_low - within_group - fixed_degree;
                        tail.lower[x] = std::max(tail.lower[x], lower);
                        if (forced_low >> x & 1) --tail.upper[x];
                        if (unique_near >> x & 1) tail.lower[x] = tail.upper[x];
                    }
                }
                if (projected) {
                    const int spare_deficit = 4 - std::popcount(forced_low);
                    for (int x = 0; x < N; ++x) {
                        if (forced_low >> x & 1) --tail.upper[x];
                        tail.lower[x] = std::max(tail.lower[x], tail.upper[x] - spare_deficit);
                    }
                }
                bool impossible = false;
                for(int x=0;x<N;++x){
                    if(tail.upper[x]<0) impossible=true;
                    if(tail.upper[x]==0) candidate &= ~at_point[x];
                    for(int y=x+1;y<N;++y) {
                        if(tail.cap[x][y]<0) impossible=true;
                        if(tail.cap[x][y]==0) candidate &= ~at_pair[x][y];
                    }
                }
                if(impossible || !tail.pair_budget(candidate, need)) return false;
                if(!tail.visit(candidate,need,required)){
                    nodes+=tail.nodes;
                    return false;
                }
                auto values=tail.chosen;
                for(auto k=A.used._Find_first();k<QUADS;k=A.used._Find_next(k))
                    values.push_back(quads[k]|(1<<11));
                for(auto k=B.used._Find_first();k<QUADS;k=B.used._Find_next(k))
                    if(!shared.test(k)) values.push_back(quads[k]|(1<<12));
                for(int t:row.root.blocks) values.push_back(t|(3<<11));
                assert(values.size()==static_cast<std::size_t>(target));
                std::sort(values.begin(),values.end());
                for(int w:values) out<<w<<'\n';
                std::cout<<"SAT "<<target<<std::endl;
                return true;
            };
            if (blocked.empty()) {
                for (std::size_t j = starts[i]; j < relatives.size(); ++j)
                    if (try_join(j)) return 0;
            } else {
                const auto first_group = starts[i] / 64;
                const auto first_bit = starts[i] % 64;
                const auto last_bits = relatives.size() % 64;
                const auto selected = order_key(A.used);
                for (std::size_t group = first_group; group < groups; ++group) {
                    uint64_t pool = std::numeric_limits<uint64_t>::max();
                    if (group == first_group) pool <<= first_bit;
                    if (group + 1 == groups && last_bits) pool &= (uint64_t{1} << last_bits) - 1;
                    for (int k : selected) {
                        pool &= ~blocked[group][k];
                        if (!pool) break;
                    }
                    for (; pool; pool &= pool - 1) {
                        const auto j = group * 64 + std::countr_zero(pool);
                        if (try_join(j)) return 0;
                    }
                }
            }
            if(++progress % 50 == 0) {
                std::cout<<"row "<<i<<" pairs "<<count_pairs<<" disjoint "<<disjoint<<" nodes "<<nodes;
                if (projected) std::cout << " projection exclusions " << projection_exclusions;
                std::cout << std::endl;
            }
        }
    }
    if (no_rich_pair17) std::cout << "pairs excluded by deficit budget " << profile_exclusions << '\n';
    if (projected) std::cout << "pairs excluded by projections " << projection_exclusions << '\n';
    std::cout<<"UNSAT "<<target<<" pairs "<<count_pairs<<" disjoint "<<disjoint
              <<" too few blocks "<<shortfall<<" tail nodes "<<nodes<<std::endl;
}
