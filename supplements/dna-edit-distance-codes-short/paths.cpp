// Enumerate maximal codes reached by one addition, deletion, or exchange.
// Usage: paths FLOOR START CORE [LIMIT]. Input files contain digits 0..3.
// A state is its exact symmetric difference from START. Hashes index the
// table only. Vector equality decides whether a code was already visited.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
#ifdef __AVX2__
#include <immintrin.h>
#endif

namespace {
using namespace std;
constexpr int N = 1 << 14;
constexpr int OWN = 8192;
using Word = uint16_t;
using State = vector<Word>;
using Clock = chrono::steady_clock;

struct Hash {
    size_t operator()(const State &x) const {
        uint64_t r = 1;
        for (auto v : x) r = (r ^ v) * 1099511628211ULL;
        return r;
    }
};
void check(bool valid, const char* message) {
    if (!valid) throw runtime_error(message);
}
string digits(int v) {
    string s(7,'0');
    for (int i=6; i>=0; --i, v>>=2) s[i] += v&3;
    return s;
}
Word indexOf(const string &s) {
    check(s.size()==7,"length");
    unsigned v = 0;
    for (char c : s) {
        check(c>='0' && c<='3',"alphabet");
        v = 4*v+(c-'0');
    }
    return Word(v);
}
State readWords(const char* path) {
    ifstream in(path);
    check(bool(in),"cannot open file");
    State v;
    for (string s; in>>s;) v.push_back(indexOf(s));
    sort(v.begin(),v.end());
    check(in.eof() && adjacent_find(v.begin(),v.end())==v.end(),"file format");
    return v;
}

array<State,N> ball;
alignas(64) int16_t degree[N] = {};
Word owners[N] = {};
bool initial[N] = {};
bool fixedPart[N] = {};
bool conflict(Word a, Word b) {
    const auto &v = ball[a];
    return binary_search(v.begin(),v.end(),b);
}
void setup() {
    for (int i=0;i<N;++i) {
        auto &v = ball[i];
        string s = digits(i);
        for (int a=0;a<7;++a) {
            for (int b=a+1;b<7;++b)
                for (int j=0;j<16;++j) {
                    string t = s;
                    t[a] = '0'+(j>>2);
                    t[b] = '0'+(j&3);
                    v.push_back(indexOf(t));
                }
            string t = s.substr(0,a)+s.substr(a+1);
            for (int b=0;b<7;++b)
                for (char j='0';j<='3';++j)
                    v.push_back(indexOf(t.substr(0,b)+j+t.substr(b)));
        }
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
        check(conflict(i,i),"center");
    }
    for (int i=0;i<N;++i)
        for (Word j:ball[i]) check(conflict(j,i),"symmetry");
}
bool inCode(Word v) { return degree[v]>=OWN; }
void flip(Word v) {
    int delta = inCode(v) ? -1 : 1;
    if (delta>0) check(degree[v]==0,"conflict in proposed code");
    else check(degree[v]==OWN+1,"invalid old word");
    for (Word k:ball[v]) {
        degree[k] += delta;
        owners[k] ^= v;
    }
    degree[v] += delta*OWN;
}
void setState(const State &changes, bool forward) {
    for (Word v:changes) if (initial[v]==forward) flip(v);
    for (Word v:changes) if (initial[v]!=forward) flip(v);
}

// Only transformations fixing the 354-word core can stabilize a code
// in these components. Check the five nonidentity maps of this subgroup.
using Map = array<Word,N>;
vector<Map> symmetries;
void makeMaps(const State &core) {
    for (string p:{"0123","0231","0312"}) for (bool rev:{false,true}) {
        if (p=="0123" && !rev) continue;
        Map &f = symmetries.emplace_back();
        for (int i=0;i<N;++i) {
            string t = digits(i);
            if (rev) reverse(t.begin(),t.end());
            for (char &c:t) c=p[c-'0'];
            f[i]=indexOf(t);
        }
        for (Word x:core) check(fixedPart[f[x]],"core symmetry");
    }
}
int stabilizer(const State &start, const State &changes) {
    int k=1;
    for (const Map &f:symmetries) {
        bool ok=true;
        for (Word x:start)
            if (inCode(x) && !inCode(f[x])) {ok=false; break;}
        if (!ok) continue;
        for (Word x:changes)
            if (!initial[x] && !inCode(f[x])) {ok=false; break;}
        k+=ok;
    }
    return k;
}

struct Choice {
    Word add;
    State lost;
};
vector<Choice> options(int limit) {
    vector<Choice> out;
    auto visit = [&](Word i) {
        check(degree[i]>0 && degree[i]<=limit,"nonmaximal state");
        auto &item = out.emplace_back(Choice{i,{}});
        if (degree[i]==1) item.lost.push_back(owners[i]);
        else for (Word v:ball[i]) if (inCode(v)) item.lost.push_back(v);
        check(int(item.lost.size())==degree[i],"count check");
    };
#ifdef __AVX2__
    __m256i hi = _mm256_set1_epi16(limit+1);
    for (int i=0;i<N;i+=16) {
        auto v = _mm256_load_si256(reinterpret_cast<const __m256i *>(degree+i));
        unsigned m = unsigned(_mm256_movemask_epi8(_mm256_cmpgt_epi16(hi,v))) & 0x55555555U;
        for (;m;m&=m-1) visit(Word(i+countr_zero(m)/2));
    }
#else
    for (int i=0;i<N;++i) if (degree[i]<=limit) visit(i);
#endif
    return out;
}

int solve(int floor, const State &start, const State &core, size_t limit) {
    check(includes(start.begin(),start.end(),core.begin(),core.end()),"core subset");
    check(370<=floor && floor<=376 && int(start.size())>=floor && start.size()<=376,"sizes");
    auto begin = Clock::now();
    for (Word x:start) { initial[x]=true; flip(x); }
    for (Word x:core) fixedPart[x]=true;
    makeMaps(core);
    unordered_set<State,Hash> seen;
    deque<const State*> queue;
    auto submit = [&](const State &s) {
        auto [it,ok] = seen.insert(s);
        if (ok) queue.push_back(&*it);
    };
    submit({});
    array<uint64_t,378> bySize{}, fixedSum{};
    array<int,378> missing{}, furthest{};
    uint64_t tested = 0, edges = 0;
    auto report = [&](bool complete) {
        cout << (complete ? "complete " : "progress ") << tested << " queued " << queue.size()
             << " moves " << edges << " seconds " << chrono::duration<double>(Clock::now()-begin).count();
        for(int i=376;i>=floor;--i)
            cout << " [" << i << " count " << bySize[i] << " core " << missing[i] << " seed " << furthest[i] << " fixed " << fixedSum[i] << "]";
        cout << endl;
    };
    State target, diff, chosen;
    while (!queue.empty()) {
        const auto &s = *queue.front();
        queue.pop_front();
        setState(s,true);
        int omitted = 0, removed = 0;
        for (Word v:s) {
            omitted += fixedPart[v];
            removed += initial[v];
        }
        int size = int(start.size()) + int(s.size()) - 2*removed;
        check(size>=floor && size<=376,"state size");
        ++bySize[size];
        fixedSum[size]+=stabilizer(start,s);
        missing[size]=max(missing[size],omitted);
        furthest[size]=max(furthest[size],removed);
        auto choices=options(size-floor+1);
#ifdef BACKWARD
        reverse(choices.begin(),choices.end());
#endif
        for (const Choice &x:choices) {
            // One greedy completion suffices. Every reachable subset on
            // this side of the edge is contained in the resulting code.
            ++edges;
            chosen.assign(1,x.add);
            for (const Choice &y:choices) {
                if (y.add==x.add || y.lost.size()>x.lost.size()) continue;
                if (!includes(x.lost.begin(),x.lost.end(),y.lost.begin(),y.lost.end())) continue;
                bool ok = true;
                for (Word v:chosen) if (conflict(v,y.add)) {ok=false; break;}
                if (ok) chosen.push_back(y.add);
            }
            diff = x.lost;
            diff.insert(diff.end(),chosen.begin(),chosen.end());
            sort(diff.begin(),diff.end());
            target.clear();
            set_symmetric_difference(s.begin(),s.end(),diff.begin(),diff.end(),back_inserter(target));
            if (size+int(chosen.size())-int(x.lost.size())>=377) {
                setState(s,false);
                setState(target,true);
                cout << "witness" << endl;
                for (int i=0;i<N;++i) if(inCode(i)) cout << digits(i) << '\n';
                cout << flush;
                return 3;
            }
            submit(target);
        }
        setState(s,false);
        ++tested;
        if (tested==1 || tested==1000 || tested%50000==0) report(false);
        if (seen.size()>limit) { report(false); return 2; }
    }
    report(true);
    return 0;
}
}
int main(int argc, char **argv) {
    try {
        check(argc==4 || argc==5, "usage: paths FLOOR START CORE [LIMIT]");
        auto start=readWords(argv[2]), core=readWords(argv[3]);
        setup();
        return solve(stoi(argv[1]),start,core,argc==5 ? stoull(argv[4]) : 3000000ULL);
    } catch (const std::exception &e) {
        std::cerr << "error " << e.what() << std::endl;
        return 1;
    }
}
