// Optional C++20 decision procedure for the orbit exclusions in verify_extension.py.
// Graphs are undirected. An input instance lists the order, number of edges,
// required independence number and number of checks, followed by the edges.
// A check supplies one forced vertex and the vertices to erase after success.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using std::cin;
using std::cout;
using std::vector;

template<int K> struct Bits {
    std::array<Word,K> a{};
    void set(int i) { a[i/64] |= Word(1) << (i%64); }
    void erase(int i) { a[i/64] &= ~(Word(1) << (i%64)); }
    bool has(int i) const { return (a[i/64] >> (i%64)) & 1; }
    bool any() const {
        Word u=0;
        for (auto v : a) u |= v;
        return u!=0;
    }
    int size() const {
        int n=0;
        for (auto v : a) n += std::popcount(v);
        return n;
    }
    int pop() {
        for (int j=0; j<K; ++j) if (a[j]) {
            int v = 64*j + std::countr_zero(a[j]);
            a[j] &= a[j]-1;
            return v;
        }
        throw std::logic_error("empty bit set");
    }
    Bits operator&(const Bits& b) const {
        Bits r;
        for (int j=0; j<K; ++j) r.a[j]=a[j]&b.a[j];
        return r;
    }
    Bits operator-(const Bits& b) const {
        Bits r;
        for (int j=0; j<K; ++j) r.a[j]=a[j]&~b.a[j];
        return r;
    }
};

template<int K> struct Search {
    using Set=Bits<K>;
    vector<Set> edge;
    vector<std::pair<int,Set>> changes;

    // Greedily partition the remaining graph into cliques. Each may
    // contribute at most one vertex to an independent set.
    bool enough(Set left, int k) const {
        while (left.any()) {
            Set part=left;
            while (part.any()) {
                int i=part.pop();
                left.erase(i);
                part=part&edge[i];
            }
            if (--k==0) return true;
        }
        return false;
    }

    // If N(v) minus u is a clique, some maximum set takes exactly one
    // endpoint of uv. A set avoiding both can exchange at most one
    // vertex for v. Delete the two endpoints and their common neighbors.
    // Join the two exclusive neighborhoods so that at least one of them
    // stays unused. This is equivalent to being able to restore v or u.
    bool pair_step(Set live, int k, int v, int u) {
        live.erase(v);
        live.erase(u);
        live=live-(edge[v]&edge[u]);
        Set left=live&edge[v], right=live&edge[u];
        auto checkpoint=changes.size();
        while (left.any()) {
            int i=left.pop();
            Set added=right-edge[i];
            if (!added.any()) continue;
            changes.emplace_back(i,added);
            while (added.any()) {
                int j=added.pop();
                edge[i].set(j);
                edge[j].set(i);
            }
        }
        bool found=reaches(live,k-1);
        while (changes.size()>checkpoint) {
            auto [i,added]=changes.back();
            changes.pop_back();
            while (added.any()) {
                int j=added.pop();
                edge[i].erase(j);
                edge[j].erase(i);
            }
        }
        return found;
    }

    bool reaches(Set live, int k) {
        while (k>0) {
            if (live.size()<k) return false;
            int leaf=-1, degree_two=-1, high=-1, pivot=-1;
            for (Set q=live; q.any();) {
                int v=q.pop(), d=(edge[v]&live).size();
                if (d<2) {leaf=v; break;}
                if (d==2) degree_two=v;
                if (d>high) {high=d; pivot=v;}
            }
            // An isolated vertex or leaf can always be selected.
            if (leaf>=0) {
                live.erase(leaf);
                live=live-edge[leaf];
                --k;
                continue;
            }
            if (degree_two>=0) {
                Set pair=edge[degree_two]&live;
                int a=pair.pop(), b=pair.pop();
                if (!edge[a].has(b)) return pair_step(live,k,degree_two,a);
                live.erase(degree_two);
                live.erase(a);
                live.erase(b);
                --k;
                continue;
            }
            int drop=-1, x=-1, y=-1;
            for (Set q=live; q.any() && drop<0;) {
                int v=q.pop();
                Set near=edge[v]&live;
                if (near.size()>5) continue;
                int a=-1,b=-1;
                for (Set r=near; r.any();) {
                    int u=r.pop();
                    Set outside=near-edge[u];
                    outside.erase(u);
                    // Every independent set using u can replace it by v.
                    if (!outside.any()) {drop=u; break;}
                    if (a<0) {a=u; b=outside.pop();}
                }
                if (x>=0 || drop>=0) continue;
                // Removing one vertex to obtain a clique must cover any
                // particular missing edge. Only its endpoints need testing.
                for (int u : {a,b}) {
                    Set rest=near;
                    rest.erase(u);
                    bool clique=true;
                    while (rest.any()) {
                        int z=rest.pop();
                        if ((rest-edge[z]).any()) {clique=false; break;}
                    }
                    if (clique) {x=v; y=u; break;}
                }
            }
            if (drop>=0) {live.erase(drop); continue;}
            if (x>=0) return pair_step(live,k,x,y);
            if (!enough(live,k)) return false;
            live.erase(pivot);
            if (reaches(live,k)) return true;
            live=live-edge[pivot];
            --k;
        }
        return true;
    }
};

int read_int(int low,int high) {
    int x;
    if (!(cin>>x) || x<low || x>high) throw std::invalid_argument("graph input");
    return x;
}

template<int K> void verify(int n) {
    int m=read_int(0,n*(n-1)/2);
    int target=read_int(1,n);
    int tests=read_int(1,n);
    Search<K> s;
    s.edge.resize(n);
    Bits<K> live;
    for (int i=0; i<n; ++i) live.set(i);
    for (int i=0; i<m; ++i) {
        int a=read_int(0,n-1), b=read_int(0,n-1);
        if (a>=b || s.edge[a].has(b)) throw std::invalid_argument("edge");
        s.edge[a].set(b);
        s.edge[b].set(a);
    }
    for (int i=0; i<tests; ++i) {
        int v=read_int(0,n-1), count=read_int(1,n);
        if (!live.has(v)) throw std::invalid_argument("previously erased vertex");
        auto rest=live-s.edge[v];
        rest.erase(v);
        if (s.reaches(rest,target-1)) {
            cout << "feasible " << v << std::endl;
            return;
        }
        for (int j=0; j<count; ++j) {
            int u=read_int(0,n-1);
            if (!live.has(u)) throw std::invalid_argument("vertex");
            live.erase(u);
        }
        if (live.has(v)) throw std::invalid_argument("missing representative");
        cout << v << " " << live.size() << std::endl;
    }
}

int main() {
    int n=read_int(1,1024);
    if (n<=64) verify<1>(n);
    else if (n<=512) verify<8>(n);
    else verify<16>(n);
    return 0;
}
