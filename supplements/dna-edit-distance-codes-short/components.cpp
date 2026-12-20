// Connected sets for the separation argument in verify_separation.py.
// The Python driver computes all blockers and checks emitted sets again.
#define SEPARATION_ONLY
#include "circuits.cpp"
#include <sstream>

namespace {
struct Instance {
    int radius = 0;
    vector<int> old, minimum;
    vector<Event> ev;
    vector<Row> rows;
    void read() {
        int n, count;
        require(bool(cin >> radius >> n >> count) && 1 <= radius && radius <= K &&
                1 <= n && n <= MAXOLD && 0 <= count && count <= N, "header");
        rows.resize(n);
        old.resize(n);
        bitset<N> exists;
        for (int j=0; j<n; ++j) {
            require(bool(cin >> old[j]) && old[j]>=0 && old[j]<N, "word");
            require(!j || old[j]>old[j-1], "unordered core");
            require((near_word[old[j]] & exists).none(), "invalid core");
            exists.set(old[j]);
        }
        ev.resize(count);
        minimum.resize(count);
        for (int i=0; i<count; ++i) {
            auto& e=ev[i];
            require(bool(cin >> e.word >> minimum[i] >> e.size) &&
                    e.word>=0 && e.word<N && !exists[e.word] &&
                    0<=minimum[i] && minimum[i]<=i &&
                    1<=e.size && e.size<=radius, "event");
            exists.set(e.word);
            int k=0;
            for (int j=0; j<n; ++j) if (near_word[e.word].test(old[j])) {
                int supplied;
                require(k<e.size && bool(cin >> supplied) && supplied==j, "wrong blockers");
                e.vertex[k++]=uint16_t(j);
                e.need.set(j);
                rows[j].ids.push_back(i);
            }
            require(k==e.size, "event degree");
        }
        string extra;
        require(!(cin>>extra), "extra input");
        for (auto& row: rows) row.prepare(n,ev);
    }
};
struct Scan {
    const Instance& data;
    vector<uint8_t> excluded;
    vector<int> undo;
    array<int,K> used{};
    vector<int> chosen;
    uint64_t nodes=0, matches=0;
    int root=-1;

    explicit Scan(const Instance& d): data(d), excluded(d.ev.size()), chosen(d.ev.size()) {}

    void visit(int b, int h, const Mask& selected, const Mask& once) {
        ++nodes;
        int pivot=once.first();
        if (h>=b && (pivot<0 || h==1)) {
            ++matches;
            ostringstream line;
            line << "match";
            for (int i=0; i<h; ++i) line << " " << chosen[i];
            line << "\n";
            #pragma omp critical(write_match)
            cout << line.str();
        }
        // If a core word is covered just once, complete its coverage
        // first. Otherwise try all paid words touching this component.
        Mask take;
        if (pivot>=0) take.set(pivot);
        else take=selected;
        size_t saved=undo.size();
        for (int v; (v=take.first())>=0; ) {
            take.a[v/64]&=~(uint64_t(1)<<(v%64));
            const Row& row=data.rows[v];
            int begin=lower_bound(row.ids.begin(),row.ids.end(),root)-row.ids.begin();
            int end=int(row.ids.size());
            for (int off=(begin&~31); off<end; off+=32) {
                // Align to the padded vector and trim the two ends.
                uint32_t ok=row.fitting(off,data.radius-b,used.data(),b);
                if (off<begin) ok&=~uint32_t(0)<<(begin-off);
                if (end-off<32) ok&=(uint32_t(1)<<(end-off))-1;
                for (; ok; ok&=ok-1) {
                    int id=row.ids[off+countr_zero(ok)];
                    if (excluded[id] || data.minimum[id]<root) continue;
                    const auto& e=data.ev[id];
                    bool allowed=true;
                    for (int i=0; i<h; ++i) if (near_word[e.word][data.ev[chosen[i]].word]) {
                        allowed=false;
                        break;
                    }
                    if (!allowed) continue;
                    int next=b;
                    for (int i=0; i<e.size; ++i) if (!selected.has(e.vertex[i])) {
                        require(next<data.radius, "budget");
                        used[next++]=e.vertex[i];
                    }
                    require(h<int(chosen.size()), "stack");
                    chosen[h]=id;
                    visit(next,h+1,selected|e.need,once.update_once(e.need,selected));
                    excluded[id]=1;
                    undo.push_back(id);
                }
            }
        }
        while (undo.size()>saved) {
            excluded[undo.back()]=0;
            undo.pop_back();
        }
    }

    void start(int id) {
        root=id;
        const auto& e=data.ev[id];
        for (int j=0; j<e.size; ++j) used[j]=e.vertex[j];
        chosen[0]=id;
        visit(e.size,1,e.need,e.need);
        require(undo.empty(), "undo");
    }
};
}
int main(int argc, char** argv) {
    try {
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        require(argc==1 || argc==2, "threads");
        int nt=argc==1?1:stoi(argv[1]);
        require(nt>=1 && nt<=64, "thread count");
        neighborhoods();
        Instance data;
        data.read();
        uint64_t nodes=0, matches=0;
        int roots=0;
        #pragma omp parallel num_threads(nt) reduction(+:nodes,matches,roots)
        {
            Scan search(data);
            #pragma omp for schedule(dynamic,1)
            for (int i=0; i<int(data.ev.size()); ++i) if (data.minimum[i]==i) {
                search.start(i);
                ++roots;
            }
            nodes+=search.nodes;
            matches+=search.matches;
        }
        cout << "done " << roots << " " << nodes << " " << matches << endl;
        require(bool(cout), "output");
    } catch (const exception& e) {
        cerr << "failure " << e.what() << endl;
        return 2;
    }
}
