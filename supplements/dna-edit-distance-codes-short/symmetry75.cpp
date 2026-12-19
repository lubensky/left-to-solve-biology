// Recheck the size bound for quaternary edit codes with a symmetry.
// Build: g++ -O3 -march=native -std=c++20 -fopenmp symmetry75.cpp -o symmetry75
// Run:   ./symmetry75 1032 21 4
// Run a complete classification at 20 with ./symmetry75 1032 catalog 4
// Input is a letter permutation, optionally followed by R for reversal.
// No external data, previous search results, time limits or random choices.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int N = 16384;
using Word = std::array<unsigned char, 7>;
using Perm = std::array<int, 4>;
struct Vertex {
    std::vector<int> members;
    std::vector<uint64_t> adj;
    int degree = 0;
    int size() const { return static_cast<int>(members.size()); }
    bool meets(int j) const { return (adj[j/64] >> (j%64)) & 1; }
    void add(int j) { adj[j/64] |= uint64_t(1) << (j%64); ++degree; }
};
std::array<Word, N> words;
std::vector<Vertex> vertices;
std::array<int, N> owner;

int enc(const Word& w) {
    int n = 0;
    for (auto x : w) n = 4*n + x;
    return n;
}
int distance(const Word& a, const Word& b) {
    int d[8][8];
    for (int i=0; i<8; ++i) d[i][0] = d[0][i] = i;
    for (int i=1; i<8; ++i) {
        for (int j=1; j<8; ++j) {
            d[i][j] = std::min({d[i-1][j]+1, d[i][j-1]+1,
                                 d[i-1][j-1]+(a[i-1]!=b[j-1])});
        }
    }
    return d[7][7];
}
Word act(const Word& w, const Perm& p, bool reverse) {
    Word z;
    for (int i=0; i<7; ++i) z[i] = p[w[reverse ? 6-i : i]];
    return z;
}
bool compatible(int a, int b) {
    for (int x : vertices[a].members)
        for (int y : vertices[b].members)
            if (distance(words[x], words[y]) < 5) return false;
    return true;
}
void make_graph(const Perm& p, bool rev) {
    for (int n=0; n<N; ++n) {
        int x=n;
        for (int i=6; i>=0; --i) { words[n][i] = x%4; x /= 4; }
    }
    owner.fill(-1);
    for (int n=0; n<N; ++n) if (owner[n] == -1) {
        std::vector<int> orbit;
        Word w = words[n];
        do {
            orbit.push_back(enc(w));
            w = act(w, p, rev);
        } while (w != words[n]);
        bool ok = true;
        for (int a : orbit) for (int b : orbit)
            if (a < b && distance(words[a], words[b]) < 5) ok = false;
        int id = ok ? static_cast<int>(vertices.size()) : -2;
        for (int a : orbit) owner[a] = id;
        if (ok) vertices.push_back({orbit, {}, 0});
    }
    int n = static_cast<int>(vertices.size());
    for (auto& v : vertices) v.adj.resize((n+63)/64);
    for (int i=0; i<n; ++i) {
        for (int j=0; j<i; ++j) if (compatible(i, j)) {
            vertices[i].add(j);
            vertices[j].add(i);
        }
    }
}

// Use all alphabet permutations commuting with p, with or without
// reversal. These maps form a group, preserve the edit distance and
// send each orbit to another whole orbit. The least index of an image
// is an invariant label. A clique has a class with least (degree,label).
// Move one member of this class to its least-index representative.
std::vector<int> representatives(const Perm& p) {
    int n = static_cast<int>(vertices.size());
    std::vector<int> rep(n);
    std::iota(rep.begin(),rep.end(),0);
    Perm q{0,1,2,3};
    do {
        bool ok = true;
        for (int i=0; i<4; ++i) if (p[q[i]] != q[p[i]]) ok = false;
        if (!ok) continue;
        for (bool rev : {false,true}) for (int i=0; i<n; ++i) {
            int k = owner[enc(act(words[vertices[i].members[0]],q,rev))];
            if (k < 0 || vertices[k].degree != vertices[i].degree ||
                vertices[k].size() != vertices[i].size()) throw std::logic_error("image");
            for (int w : vertices[i].members)
                if (owner[enc(act(words[w],q,rev))] != k) throw std::logic_error("orbit");
            rep[i] = std::min(rep[i], k);
        }
    } while (std::next_permutation(q.begin(),q.end()));
    for (int r : rep) if (rep[r] != r) throw std::logic_error("class");
    return rep;
}

bool catalog = false;
std::set<std::vector<int>> classes;
void record(const std::vector<int>& code) {
    if (code.size() != 20) throw std::logic_error("larger symmetric code");
    for (int x : code) for (int y : code) {
        if (x != y && distance(words[x], words[y]) < 5) throw std::logic_error("distance");
    }
    // This also checks extensions by words outside the prescribed orbits.
    for (int u=0; u<N; ++u) {
        bool ok=true;
        for (int x : code) if (distance(words[u],words[x]) < 5) { ok=false; break; }
        if (ok) throw std::logic_error("unrestricted extension");
    }
    std::vector<int> canon;
    Perm q{0,1,2,3};
    do {
        for (bool rev : {false,true}) {
            std::vector<int> image;
            for (int x : code) image.push_back(enc(act(words[x],q,rev)));
            std::sort(image.begin(),image.end());
            if (canon.empty() || image<canon) canon=image;
        }
    } while (std::next_permutation(q.begin(),q.end()));
    if (std::adjacent_find(canon.begin(),canon.end())!=canon.end())
        throw std::logic_error("duplicate word");
    #pragma omp critical(record75)
    { classes.insert(canon); }
}

struct Search {
    struct Layer {
        std::vector<int> pool, link;
    };
    std::array<Layer, 26> layer;
    std::array<int, 26> chosen;
    std::vector<int> answer;
    uint64_t nodes = 0;

    // Greedy first-fit coloring of a prefix. Colors contain pairwise
    // incompatible vertices. A clique inside the prefix has weight
    // at most the sum of the maximum weights of its colors.
    static int prefix(Layer& cur, int need) {
        int head[26], weight[26], colors = 0, upper = 0;
        int n = static_cast<int>(cur.pool.size());
        cur.link.resize(n);
        for (int i=0; i<n; ++i) {
            const Vertex& v = vertices[cur.pool[i]];
            int c = 0;
            while (c < colors) {
                int j = head[c];
                while (j >= 0 && !v.meets(cur.pool[j])) j = cur.link[j];
                if (j < 0) break;
                ++c;
            }
            if (c == colors) {
                head[c] = -1;
                weight[c] = 0;
                ++colors;
            }
            int top = std::max(weight[c], v.size());
            upper += top - weight[c];
            if (upper >= need) return i;
            weight[c] = top;
            cur.link[i] = head[c];
            head[c] = i;
        }
        return n;
    }

    bool visit(int h, int need) {
        ++nodes;
        if (need <= 0) {
            answer.clear();
            for (int j=0; j<h; ++j)
                for (int v : vertices[chosen[j]].members) answer.push_back(v);
            if (catalog) { record(answer); return false; }
            return true;
        }
        auto& current = layer[h];
        const auto& list = current.pool;
        if (list.empty() || int(list.size())*vertices[list.front()].size() < need) return false;
        int first = prefix(current, need);
        // Every successful clique has a last vertex outside the
        // certified prefix. Enumerate that vertex and intersect with
        // its earlier neighbors. An insufficient bound never cuts a branch.
        for (int i=int(list.size())-1; i>=first; --i) {
            int v = list[i], rest = need-vertices[v].size();
            if (i * vertices[list.front()].size() < rest) continue;
            auto& dst = layer[h+1].pool;
            dst.clear();
            if (rest > 0) {
                for (int j=0; j<i; ++j) if (vertices[v].meets(list[j])) dst.push_back(list[j]);
            }
            chosen[h] = v;
            if (visit(h+1,rest)) return true;
        }
        return false;
    }
};
}

int main(int argc,char** argv) {
    if (argc<2 || argc>4) {
        std::cerr << "Usage: symmetry75 group [target|catalog [threads]]\n";
        return 2;
    }
    const std::string group = argv[1];
    catalog = argc>=3 && std::string(argv[2])=="catalog";
    const int goal = catalog ? 20 : argc>=3 ? std::stoi(argv[2]) : 21;
    const int threads = argc>=4 ? std::stoi(argv[3]) : 1;
    if (goal<1 || goal>24 || threads<1 || threads>64) return 2;
    const bool rev = group.size()==5 && group[4]=='R';
    if (group.size() != (rev ? 5 : 4)) return 2;
    std::string alphabet = group.substr(0,4);
    std::sort(alphabet.begin(),alphabet.end());
    if (alphabet != "0123" || group=="0123") return 2;
    Perm p;
    for (int i=0; i<4; ++i) p[i] = group[i]-'0';
    make_graph(p,rev);
    auto rep = representatives(p);
    auto key = [&](int v) { return std::pair{vertices[v].degree,rep[v]}; };
    std::vector<int> order, roots;
    for (int i=0; i<int(vertices.size()); ++i) {
        order.push_back(i);
        if (rep[i] == i) roots.push_back(i);
    }
    // A nonincreasing weight order is inherited by every sublist.
    std::stable_sort(order.begin(),order.end(),[](int i,int j) {
        return std::pair{vertices[i].size(),vertices[i].degree}
             > std::pair{vertices[j].size(),vertices[j].degree};
    });
    std::sort(roots.begin(), roots.end(), [&](int i,int j) {return key(i) < key(j);});
    std::cout << group << " vertices=" << vertices.size() << " roots=" << roots.size() << std::endl;
    std::atomic<bool> found{false};
    uint64_t nodes=0;
    int done=0;
    #pragma omp parallel num_threads(threads)
    {
        Search worker;
        #pragma omp for schedule(dynamic,1)
        for (int r=0; r<int(roots.size()); ++r) {
            if (found.load()) continue;
            int root=roots[r];
            auto& available=worker.layer[1].pool;
            available.clear();
            for (int i : order)
                if (key(i)>=key(root) && vertices[root].meets(i)) available.push_back(i);
            worker.chosen[0]=root;
            worker.nodes=0;
            bool ok = worker.visit(1, goal-vertices[root].size());
            #pragma omp critical(answer75)
            {
                if (ok && !found.load()) {
                    auto& code = worker.answer;
                    std::sort(code.begin(),code.end());
                    if (int(code.size()) < goal || std::adjacent_find(code.begin(),code.end())!=code.end())
                        throw std::logic_error("cardinality");
                    for (int x : code) {
                        if (!std::binary_search(code.begin(),code.end(),enc(act(words[x],p,rev))))
                            throw std::logic_error("symmetry");
                        for (int y : code) if (x < y && distance(words[x],words[y])<5)
                            throw std::logic_error("distance");
                    }
                    std::cout << "witness";
                    for (int x : code) {
                        std::cout << ' ';
                        for (auto v : words[x]) std::cout << int(v);
                    }
                    std::cout << std::endl;
                    found.store(true);
                }
                nodes += worker.nodes;
                if (++done % 25 == 0 || done==1)
                    std::cout << "done=" << done << " nodes=" << nodes << std::endl;
            }
        }
    }
    if (!found && done!=int(roots.size())) throw std::logic_error("incomplete");
    if (catalog) {
        for (const auto& code : classes) {
            std::cout << "class";
            for (int w : code) {
                std::cout << ' ';
                for (auto v : words[w]) std::cout << int(v);
            }
            std::cout << std::endl;
        }
        std::cout << group << " catalog=" << classes.size()
                  << " done=" << done << " nodes=" << nodes << std::endl;
        return 0;
    }
    std::cout << group << " target=" << goal << " exists=" << found.load()
              << " done=" << done << " nodes=" << nodes << std::endl;
    return 0;
}
