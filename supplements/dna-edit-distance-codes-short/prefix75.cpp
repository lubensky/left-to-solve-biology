// Self-contained enumeration for a q=4 edit code with eight equal initial letters.
// Build with g++ -std=c++20 -O3 -march=native -fopenmp prefix75.cpp -o prefix75
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;
using u64=uint64_t;
template<int N> struct Letters{
    int a[N];
    explicit Letters(int w){for(int i=N;i--;){a[i]=w&3;w>>=2;}}
};
template<int N>inline int edit(const Letters<N>& x,const Letters<N>& y){
    int d[N+1];
    for(int i=0;i<=N;i++)d[i]=i;
    for(int i=1;i<=N;i++){
        int a=d[0];d[0]=i;
        for(int j=1;j<=N;j++){
            int old=d[j];
            d[j]=min(d[j-1]+1,min(1+old,a+(x.a[i-1]!=y.a[j-1])));
            a=old;
        }
    }
    return d[N];
}
template<int N> string codeword(int w){string s(N,'0');for(int i=N;i--;){s[i]+=w&3;w>>=2;}return s;}
template<int L> struct alignas(32) Set {
    u64 d[L]{};
    void set(int i){d[i/64]|=1ull<<(i%64);}
    void del(int i){d[i/64]&=~(1ull<<(i%64));}
    bool test(int i)const{return d[i/64]&(1ull<<(i%64));}
    int size()const{int n=0;for(auto u:d)n+=popcount(u);return n;}
    bool any()const{u64 b=0;for(auto u:d)b|=u;return b;}
    int first()const{for(int j=0;j<L;++j)if(d[j])return 64*j+countr_zero(d[j]);return -1;}
    Set operator&(const Set& z)const{Set b;for(int j=0;j<L;j++)b.d[j]=d[j]&z.d[j];return b;}
    Set operator-(const Set& z)const{Set b;for(int j=0;j<L;j++)b.d[j]=d[j]&~z.d[j];return b;}
    void intersect(const Set& z){for(int j=0;j<L;j++)d[j]&=z.d[j];}
    template<class F> void each(F f)const{for(int j=0;j<L;++j)for(u64 b=d[j];b;b&=b-1)f(64*j+countr_zero(b));}
};

namespace {
constexpr int N=4096;
using Code=array<int,8>;
using Mask=Set<64>;
static int image[48][N], low[N];
static Mask graph6[N];
static double starttime=omp_get_wtime();
static void insist(bool ok,const char* s){if(!ok)throw runtime_error(s);}
static void initialize(int nt){
    string q="0123";
    int count=0;
    do{
        for(int w=0;w<N;++w){
            int a=0,b=0;
            for(int j=0;j<6;++j){
                int d=q[(w>>(2*j))&3]-'0';
                a|=d<<(2*j);b=4*b+d;
            }
            image[count][w]=a;
            image[count+1][w]=b;
        }
        count+=2;
    }while(next_permutation(q.begin(),q.end()));
    insist(count==48,"group");
    for(int w=0;w<N;++w){
        low[w]=w;
        for(auto& q:image)low[w]=min(low[w],q[w]);
    }
    vector<Letters<6>> words;
    for(int w=0;w<N;++w)words.emplace_back(w);
    #pragma omp parallel for schedule(dynamic,8) num_threads(nt)
    for(int u=0;u<N;++u)
        for(int v=0;v<N;++v)if(edit(words[u],words[v])>=5)graph6[u].set(v);
}
static bool first_two(int u,int v){
    if(low[u]!=u||v<=u||low[v]<u||!graph6[u].test(v))return false;
    for(auto& g:image)
        if((g[u]==u&&g[v]<v)||(g[v]==u&&g[u]<v))return false;
    return true;
}
static bool canonical(const Code& c){
    for(auto& g:image){
        Code y;
        for(int i=0;i<8;++i)y[i]=g[c[i]];
        sort(y.begin(),y.end());
        if(y<c)return false;
    }
    return true;
}
struct Record{
    array<u64,9> visits{};
    vector<Code> codes;
    void finish(const Code& c){
        if(!canonical(c))return;
        Mask extra=graph6[c[0]];
        for(int i=1;i<8;++i){
            for(int j=0;j<i;++j)insist(c[j]<c[i]&&graph6[c[j]].test(c[i]),"clique");
            extra.intersect(graph6[c[i]]);
        }
        insist(!extra.any(),"nine words");
        codes.push_back(c);
    }
    // Entries of p are positions in the ascending list of common
    // neighbours. As each is selected, remove it for later branches.
    template<int L>
    void extend(const Set<L>* edge,const int* words,Set<L> p,Code& c,int t){
        int left=p.size();
        if(t==7){
            visits[8]+=left;
            p.each([&](int i){c[7]=words[i];finish(c);});
            return;
        }
        int need=8-t;
        for(int j=0;j<L && left>=need;++j){
            while(p.d[j] && left>=need){
                int i=64*j+countr_zero(p.d[j]);
                p.del(i);--left;++visits[t+1];
                c[t]=words[i];
                extend<L>(edge,words,p&edge[i],c,t+1);
            }
        }
    }
    template<int L>
    void compact(const Mask& choices,Code& c){
        vector<int> words;
        choices.each([&](int i){words.push_back(i);});
        int n=words.size();
        insist(n<=L*64,"width");
        vector<Set<L>> edge(n);
        Set<L> all;
        for(int i=0;i<n;++i){
            all.set(i);
            const Mask& row=graph6[words[i]];
#ifdef __BMI2__
            int pos=0;
            for(int j=0;j<64;++j)if(choices.d[j]){
                int len=popcount(choices.d[j]),off=pos%64;
                u64 part=_pext_u64(row.d[j],choices.d[j]);
                edge[i].d[pos/64]|=part<<off;
                if(len+off>64)edge[i].d[pos/64+1]|=part>>(64-off);
                pos+=len;
            }
            insist(pos==n,"popcount");
#else
            for(int j=0;j<n;++j)if(row.test(words[j]))edge[i].set(j);
#endif
        }
        extend<L>(edge.data(),words.data(),all,c,2);
    }
    void process(int u,int v,bool direct){
        Code c{u,v};
        Mask p=graph6[u]&graph6[v];
        p.each([&](int w){if(w<=v || low[w]<u)p.del(w);});
        ++visits[2];
        int n=p.size();
        if(n<6)return;
        if(direct){
            static const auto ids=[](){array<int,N> a;iota(a.begin(),a.end(),0);return a;}();
            extend<64>(graph6,ids.data(),p,c,2);
        }else if(n<=128)compact<2>(p,c);
        else if(n<=256)compact<4>(p,c);
        else if(n<=512)compact<8>(p,c);
        else if(n<=768)compact<12>(p,c);
        else if(n<=1024)compact<16>(p,c);
        else if(n<=1536)compact<24>(p,c);
        else if(n<=2048)compact<32>(p,c);
        else compact<64>(p,c);
    }
};

using Wide=Set<256>;
static Wide graph7[4*N];
static void big_graph(int nt){
    vector<Letters<7>> words;
    for(int w=0;w<4*N;++w)words.emplace_back(w);
    #pragma omp parallel for schedule(dynamic,8) num_threads(nt)
    for(int u=0;u<4*N;++u)for(int v=0;v<4*N;++v){
        unsigned x=u^v;
        if(popcount((x|(x>>1))&0x5555u)>=5&&edit(words[u],words[v])>=5)graph7[u].set(v);
    }
}
using Result=array<int,18>;
static set<Result> solutions;

static void accept(const Code& prefix,const vector<int>& words,const vector<int>& chosen){
    insist(chosen.size()==10,"ten additional words");
    Result c{};
    copy(prefix.begin(),prefix.end(),c.begin());
    for(int j=0;j<10;++j)c[8+j]=words[chosen[j]];
    sort(c.begin(),c.end());
    Wide live=graph7[c[0]];
    for(int i=1;i<18;++i){
        live.intersect(graph7[c[i]]);
        for(int j=0;j<i;++j)
            insist(edit(Letters<7>(c[i]),Letters<7>(c[j]))>=5,"witness distance");
    }
    insist(!live.any(),"nineteenth word");
    #pragma omp critical(record)
    {solutions.insert(c);}
}

// Color up to k-1 independent sets. A k-clique must contain
// one of the still uncolored vertices. Branch on its first such vertex.
template<int L>
static void clique(const vector<Set<L>>& edge,Set<L> p,int k,vector<int>& chosen,
                   const Code& prefix,const vector<int>& words){
    if(k==0){accept(prefix,words,chosen);return;}
    if(p.size()<k)return;
    Set<L> rest=p;
    for(int color=1;color<k;++color){
        Set<L> can=rest;
        for(int i=0;i<L;++i)while(can.d[i]){
            int w=64*i+countr_zero(can.d[i]);
            rest.del(w);can.del(w);
            for(int j=i;j<L;++j)can.d[j]&=~edge[w].d[j];
        }
        if(!rest.any())return;
    }
    for(int i=0;i<L;++i)while(rest.d[i]){
        int w=64*i+countr_zero(rest.d[i]);
        rest.del(w);p.del(w);
        chosen.push_back(w);
        clique(edge,p&edge[w],k-1,chosen,prefix,words);
        chosen.pop_back();
    }
}
template<int L>
static void solve(const Code& prefix,const vector<int>& words){
    int n=int(words.size());
    insist(n<=64*L,"width");
    vector<Set<L>> edge(n);
    Set<L> p;
    for(int i=0;i<n;++i){
        p.set(i);
        for(int j=0;j<i;++j)if(graph7[words[i]].test(words[j])){
            edge[i].set(j);edge[j].set(i);
        }
    }
    vector<int> chosen;
    clique(edge,p,10,chosen,prefix,words);
}
static int check_group(const Code& c,int a,int rev){
    Code prefix;
    Wide all;
    for(int i=0;i<8;++i){
        prefix[i]=a*N+image[rev][c[i]];
        if(i==0)all=graph7[prefix[i]];
        else all.intersect(graph7[prefix[i]]);
    }
    vector<int> words;
    all.each([&](int w){insist(w/N!=a,"ninth in a group");words.push_back(w);});
    int n=int(words.size());
    if(n<=128)solve<2>(prefix,words);
    else if(n<=256)solve<4>(prefix,words);
    else if(n<=512)solve<8>(prefix,words);
    else if(n<=1024)solve<16>(prefix,words);
    else solve<256>(prefix,words);
    return n;
}
}

int main(int argc,char** argv){
    if(argc>3)return 2;
    int nt=argc>=2?stoi(argv[1]):1;
    bool direct=argc==3&&string(argv[2])=="direct";
    insist(1<=nt&&nt<=128&&(argc<3||direct),"usage: prefix75 [threads [direct]]");
    initialize(nt);
    vector<pair<int,int>> pairs;
    int roots=0;
    for(int u=0;u<N;++u)if(u==low[u]){
        ++roots;
        for(int v=u+1;v<N;++v)if(first_two(u,v))pairs.emplace_back(u,v);
    }
    cout<<"first "<<roots<<" pairs "<<pairs.size()<<endl;
    insist(roots==107&&pairs.size()==65361,"canonical pairs");
    vector<Record> local(nt);
    #pragma omp parallel for schedule(dynamic,8) num_threads(nt)
    for(int i=0;i<int(pairs.size());++i)
        local[omp_get_thread_num()].process(pairs[i].first,pairs[i].second,direct);
    u64 raw=0;
    vector<Code> codes;
    for(auto& q:local){
        raw+=q.visits[8];
        codes.insert(codes.end(),q.codes.begin(),q.codes.end());
    }
    sort(codes.begin(),codes.end());
    insist(adjacent_find(codes.begin(),codes.end())==codes.end(),"duplicate");
    cout<<"raw "<<raw<<" canonical "<<codes.size()<<endl;
    insist(raw==26860&&codes.size()==23429,"class total");
    big_graph(nt);
    u64 calls=0,vertices=0;
    #pragma omp parallel for schedule(dynamic,8) num_threads(nt) reduction(+:calls,vertices)
    for(int j=0;j<int(codes.size())*8;++j){
        ++calls;
        vertices+=check_group(codes[j/8],(j%8)/2,j%2);
    }
    cout<<"orientations "<<calls<<" total candidates "<<vertices<<endl;
    insist(calls==187432&&vertices==32824903,"coverage");
    insist(!solutions.empty(),"lower bound");
    cout<<"maximum with eight common initial symbols 18"<<endl;
    cout<<"normalized witnesses "<<solutions.size()<<endl;
    for(const Result& c:solutions){
        cout<<"witness";
        for(int w:c)cout<<" "<<codeword<7>(w);
        cout<<'\n';
    }
    cout<<"seconds "<<omp_get_wtime()-starttime<<endl;
}
