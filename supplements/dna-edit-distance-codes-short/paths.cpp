// Enumerate maximal codes reached by one addition, deletion, or exchange.
// Usage: paths FLOOR START CORE [LIMIT]. Input files contain digits 0..3.
// Compile with -DQUOTIENT to identify the six images preserving CORE.
// This requires a connected orbit of START, verified separately at floor 375.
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
#include <map>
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

#ifdef QUOTIENT
// Pick the least of the six images, first by a numerical key and then
// by the full sorted difference from the seed. Numerical ties are safe.
using Keys = array<uint64_t,6>;
array<Keys,N> imageKeys;
Keys initialKeys{};
array<State,6> bias;
uint64_t mix(uint64_t a) {
    a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
    a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
    return a ^ (a >> 31);
}
Word imageAt(int g,Word v) { return g==0 ? v : symmetries[g-1][v]; }
void makeKeys(const State &start) {
    for(int i=0;i<N;++i) for(int g=0;g<6;++g)
        imageKeys[i][g] = mix(uint64_t(imageAt(g,i))+1);
    for(int g=1;g<6;++g) {
        State v;
        for(Word x:start) v.push_back(imageAt(g,x));
        sort(v.begin(),v.end());
        set_symmetric_difference(v.begin(),v.end(),start.begin(),start.end(),back_inserter(bias[g]));
        for(Word x:bias[g]) initialKeys[g]^=imageKeys[x][0];
    }
}
Keys updated(Keys keys, const State &s) {
    for(Word x:s) for(int g=0;g<6;++g) keys[g]^=imageKeys[x][g];
    return keys;
}
State transform(int g,const State &s) {
    if(g==0) return s;
    State t,result;
    t.reserve(s.size());
    for(Word x:s) t.push_back(imageAt(g,x));
    sort(t.begin(),t.end());
    result.reserve(t.size()+bias[g].size());
    set_symmetric_difference(t.begin(),t.end(),bias[g].begin(),bias[g].end(),back_inserter(result));
    return result;
}
void canonical(State &s, const Keys &k) {
    int m=int(min_element(k.begin(),k.end())-k.begin());
    if(m==0 && count(k.begin(),k.end(),k[0])==1) return;
    State best=transform(m,s);
    for(int g=m+1;g<6;++g) if(k[g]==k[m]) best=min(best,transform(g,s));
    s.swap(best);
}
#endif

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

#ifdef SUBSETS
#ifndef QUOTIENT
#error "Counting subsets also requires -DQUOTIENT"
#endif
// A key records the number of additions, stabilizer size and counts of
// maximal supersets larger by 1, 2, 3. Count incidences by parent size.
using Signature = array<int,5>;
using Totals = array<uint64_t,3>;
map<Signature,Totals> tally;
void subsets(int floor, const State &m, const vector<Choice> &choices) {
    const int n = int(m.size()), k = n-floor;
    check(1<=k && k<=3,"deletion size");
    array<int,N> pos;
    for (int i=0;i<n;++i) pos[m[i]]=i;
    vector<vector<const Choice*>> by(n);
    for (const Choice &x:choices)
        if (int(x.lost.size())<=k) by[pos[x.lost.front()]].push_back(&x);
    struct Test {
        State lost;
        vector<Word> pre;
    };
    vector<Test> tests;
    for (const Map &p:symmetries) {
        State lost;
        for (Word w:m) if (!inCode(p[w])) lost.push_back(w);
        check(!lost.empty(),"parent stabilizer");
        if (int(lost.size())>k) continue;
        auto &t=tests.emplace_back(Test{lost,vector<Word>(n,N)});
        for (Word w:m) if (inCode(p[w])) t.pre[pos[p[w]]]=w;
    }
    uint64_t plain=0;
    array<Word,64> f{};
    auto record = [&] {
        // The first k entries of f are the sorted deleted words.
        auto deleted = [&](Word w) { return f[0]==w || (k>1 && f[1]==w) || (k>2 && f[2]==w); };
        int t=1;
        for (const auto &test:tests) {
            bool ok=true;
            for (Word x:test.lost) if (!deleted(x)) {ok=false; break;}
            if (!ok) continue;
            for (int i=0;i<k;++i) {
                Word w=test.pre[pos[f[i]]];
                if (w!=N && !deleted(w)) {ok=false; break;}
            }
            t+=ok;
        }
        int nf=k;
        for (int i=0;i<k;++i) for (auto x:by[pos[f[i]]]) {
            bool ok=true;
            for (size_t j=1;j<x->lost.size();++j)
                if (!deleted(x->lost[j])) {ok=false; break;}
            if (!ok) continue;
            check(nf<64,"too many additions");
            f[nf++]=x->add;
        }
        if (nf==k && t==1) {++plain; return;}
        // Maximal cliques on the extension set have at most three vertices.
        // Count isolated vertices, edges without a triangle, and triangles.
        uint64_t adj[64];
        fill_n(adj,nf,0);
        for (int a=0;a<nf;++a) for (int b=0;b<a;++b) {
            if (a<k || !conflict(f[a],f[b])) {
                adj[a]|=uint64_t(1)<<b;
                adj[b]|=uint64_t(1)<<a;
            }
        }
        Signature sig{nf,t,0,0,0};
        for (int a=0;a<nf;++a) {
            sig[2]+=adj[a]==0;
            uint64_t below=(uint64_t(1)<<a)-1;
            for (auto bits=adj[a]&below;bits;bits&=bits-1) {
                int b=countr_zero(bits);
                auto common=adj[a]&adj[b];
                sig[3]+=common==0;
                for (auto tri=common&((uint64_t(1)<<b)-1);tri;tri&=tri-1) {
                    check(!(common&adj[countr_zero(tri)]),"four compatible additions");
                    ++sig[4];
                }
            }
        }
        check(sig[1+k]>0 && 6%t==0,"maximal incidence");
        ++tally[sig][k-1];
    };
    for (int i=0;i<n;++i) {
        f[0]=m[i];
        if (k==1) {record(); continue;}
        for (int j=i+1;j<n;++j) {
            f[1]=m[j];
            if (k==2) {record(); continue;}
            for (int l=j+1;l<n;++l) {f[2]=m[l]; record();}
        }
    }
    if (plain) {
        Signature s{k,1,0,0,0};
        s[1+k]=1;
        tally[s][k-1]+=plain;
    }
}
void finishSubsets(int floor) {
    uint64_t total=0, classes=0, incidences=0;
    for (const auto &[s,c]:tally) {
        uint64_t sum=c[0]+c[1]+c[2], parents=s[2]+s[3]+s[4];
        check(parents && sum*s[1]%parents==0,"incidence division");
        uint64_t orbits=sum*s[1]/parents;
        for (int j=0;j<3;++j) check(c[j]*s[1]==orbits*s[2+j],"incidences by size");
        uint64_t labeled=orbits*(48/s[1]);
        total+=labeled;
        classes+=orbits;
        incidences+=48*sum;
        cout<<"type";
        for (int x:s) cout<<' '<<x;
        cout<<" labeled "<<labeled<<" classes "<<orbits<<'\n';
    }
    cout<<"extendible "<<floor<<" labeled "<<total<<" classes "<<classes
        <<" incidences "<<incidences<<endl;
}
#endif

int solve(int floor, const State &start, const State &core, size_t limit) {
    check(includes(start.begin(),start.end(),core.begin(),core.end()),"core subset");
    check(370<=floor && floor<=376 && int(start.size())>=floor && start.size()<=376,"sizes");
    auto begin = Clock::now();
    for (Word x:start) { initial[x]=true; flip(x); }
    for (Word x:core) fixedPart[x]=true;
    makeMaps(core);
#ifdef QUOTIENT
    check(floor<=375,"this quotient requires the paths at size 375");
    makeKeys(start);
#endif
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
            cout << " [" << i << " count " << bySize[i] << " core " << missing[i] << " seed " << furthest[i]
#ifdef QUOTIENT
                 << " labeled "
#else
                 << " fixed "
#endif
                 << fixedSum[i] << "]";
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
#ifdef QUOTIENT
        int k=stabilizer(start,s);
        check(k>0 && 6%k==0,"group action");
        int mult=6/k;
        fixedSum[size]+=mult;
        auto sk=updated(initialKeys,s);
        State normalized=s;
        canonical(normalized,sk);
        check(s==normalized,"normalization");
#else
        fixedSum[size]+=stabilizer(start,s);
#endif
        missing[size]=max(missing[size],omitted);
        furthest[size]=max(furthest[size],removed);
        auto choices=options(size-floor+1);
#ifdef SUBSETS
        if (size>floor) {
            State parent;
            set_symmetric_difference(start.begin(),start.end(),s.begin(),s.end(),back_inserter(parent));
            check(int(parent.size())==size && k==1,"maximal parent");
            subsets(floor,parent,choices);
        }
#endif
#ifdef BACKWARD
        reverse(choices.begin(),choices.end());
#endif
        for (const Choice &x:choices) {
            // One greedy completion suffices. Every reachable subset on
            // this side of the edge is contained in the resulting code.
#ifdef QUOTIENT
            edges+=mult;
#else
            ++edges;
#endif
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
#ifdef QUOTIENT
            canonical(target,updated(sk,diff));
#endif
            submit(target);
        }
        setState(s,false);
        ++tested;
        if (tested==1 || tested==1000 || tested%50000==0) report(false);
        if (seen.size()>limit) { report(false); return 2; }
    }
#ifdef SUBSETS
    finishSubsets(floor);
#endif
    report(true);
    return 0;
}
}
int main(int argc, char **argv) {
    try {
        check(argc==4 || argc==5, "usage: paths FLOOR START CORE [LIMIT]");
        auto start=readWords(argv[2]), core=readWords(argv[3]);
        setup();
        return solve(stoi(argv[1]),start,core,argc==5 ? stoull(argv[4]) : 22000000ULL);
    } catch (const std::exception &e) {
        std::cerr << "error " << e.what() << std::endl;
        return 1;
    }
}
