// Enumerate balanced exchanges from a list of possible blocker sets.
// The caller builds and checks the completion table. No input coding
// constraints except words of length seven over the four-symbol alphabet.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

using namespace std;
using Clock = chrono::steady_clock;
constexpr int N=16384, MAXOLD=576;
#ifdef SEPARATION_ONLY
constexpr int K=15;
#else
constexpr int K=12;
#endif
static bitset<N> near_word[N];
static void require(bool test,const char* why){
    if(!test)throw runtime_error(why);
}

static void neighborhoods(){
    for(unsigned q=0;q<N;++q){
        auto& m=near_word[q];
        m.set(q);
        for(int p=0;p<14;p+=2){
            for(unsigned a=1;a<4;++a){
                unsigned x=q^(a<<p);
                m.set(x);
                for(int r=0;r<p;r+=2)for(unsigned b=1;b<4;++b)m.set(x^(b<<r));
            }
            unsigned mask=(1u<<p)-1;
            unsigned short_word=(q&mask)|((q>>(p+2))<<p);
            for(int r=0;r<14;r+=2){
                unsigned low=(1u<<r)-1;
                unsigned y=(short_word&low)|((short_word&~low)<<2);
                for(unsigned a=0;a<4;++a)m.set(y|(a<<r));
            }
        }
    }
}

struct Mask{
    array<uint64_t,MAXOLD/64> a{};
    void set(int v){a[v/64]|=uint64_t(1)<<(v%64);}
    bool has(int v) const {return (a[v/64]>>(v%64))&1;}
    int first()const{
        for(int j=0;j<int(a.size());++j)if(a[j])return 64*j+countr_zero(a[j]);
        return -1;
    }
    bool meets(const Mask& m) const{
        uint64_t out=0;
        for(size_t i=0;i<a.size();++i)out|=a[i]&m.a[i];
        return out!=0;
    }
    Mask operator|(const Mask& m)const{
        Mask out;
        for(size_t i=0;i<a.size();++i)out.a[i]=a[i]|m.a[i];
        return out;
    }
    Mask update_once(const Mask& hit,const Mask& used) const{
        Mask out;
        for(size_t i=0;i<a.size();++i)out.a[i]=(a[i]&~hit.a[i])|(hit.a[i]&~used.a[i]);
        return out;
    }
};

struct Event{
    int word=0, size=0;
    array<uint16_t,K> vertex{};
    Mask need,avoid;
};
struct Row{
    vector<int> ids;
    vector<uint8_t> slots;
    int stride=0;
    void prepare(int count,const vector<Event>& ev){
        stride=(int(ids.size())+31)&~31;
        slots.assign(size_t(stride)*(count+1),0);
        for(int j=0;j<int(ids.size());++j){
            auto& e=ev[ids[j]];
            slots[j]=uint8_t(-e.size);
            for(int k=0;k<e.size;++k)slots[(e.vertex[k]+1)*stride+j]=1;
        }
    }
    uint32_t fitting(int p,int left,const int* used,int b)const{
        const uint8_t* src=slots.data()+p;
#if defined(__AVX2__)
        // Each byte computes 128 + left - number of extra old words
        // required by this event. All values lie between 113 and 143.
        __m256i acc=_mm256_set1_epi8(static_cast<char>(128+left));
        acc=_mm256_add_epi8(acc,_mm256_loadu_si256(reinterpret_cast<const __m256i*>(src)));
        for(int j=0;j<b;++j){
            const auto* part=reinterpret_cast<const __m256i*>(src+(used[j]+1)*stride);
            acc=_mm256_add_epi8(acc,_mm256_loadu_si256(part));
        }
        return unsigned(_mm256_movemask_epi8(acc));
#else
        uint32_t mask=0;
        for(int j=0;j<32;++j){
            int x=left+int(src[j])-256;
            for(int k=0;k<b;++k)x+=src[(used[k]+1)*stride+j];
            mask|=unsigned(x>=0)<<j;
        }
        return mask;
#endif
    }
};

#ifndef SEPARATION_ONLY
struct Search{
    int limit=0,root=0;
    vector<int> old;
    vector<Event> ev;
    vector<Row> rows;
    vector<uint8_t> excluded;
    vector<int> undo;
    array<int,K> stack{},used{};
    uint64_t nodes=0;
    array<uint64_t,K+1> strict{};
    Clock::time_point epoch=Clock::now();

    void load(bool old_check){
        int count;
        require(bool(cin>>limit>>count) && limit>=2 && limit<=K && count>=0 && count<=500000,"header");
        ev.resize(count);
        array<int,N> rank{};
        rank.fill(-1);
        for(auto& e:ev){
            require(bool(cin>>e.word>>e.size)&&e.word>=0&&e.word<N&&e.size>=2&&e.size<=limit,"event");
            for(int j=0;j<e.size;++j){
                int v;
                require(bool(cin>>v)&&v>=0&&v<N&&v!=e.word&&near_word[e.word].test(v),"edge");
                require(!j||v>e.vertex[j-1],"ordering");
                e.vertex[j]=uint16_t(v);
                if(rank[v]<0){rank[v]=0;old.push_back(v);}
            }
        }
        string extra;
        require(!(cin>>extra),"trailing fields");
        sort(old.begin(),old.end());
        int n=old.size();
        require(n<=MAXOLD,"old size");
        rows.resize(n);
        excluded.resize(count);
        vector<Mask> conflict(N);
        for(int j=0;j<n;++j)rank[old[j]]=j;
        for(int v=0;v<N;++v)for(int j=0;j<n;++j)
            if(near_word[v][old[j]])conflict[v].set(j);
        vector<Mask> other(n);
        if(old_check)for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(i!=j && near_word[old[i]][old[j]])other[i].set(j);
        for(int id=0;id<count;++id){
            auto& e=ev[id];
            e.avoid=conflict[e.word];
            Mask extra_old;
            for(int k=0;k<e.size;++k){
                int v=rank[e.vertex[k]];
                e.vertex[k]=uint16_t(v);
                require(!extra_old.has(v),"incompatible old words");
                extra_old=extra_old|other[v];
                e.need.set(v);
                e.avoid.a[v/64]&=~(uint64_t(1)<<(v%64));
                rows[v].ids.push_back(id);
            }
            e.avoid=e.avoid|extra_old;
        }
        for(auto& row:rows)row.prepare(n,ev);
    }

    bool strict_hall(int b)const{
        array<unsigned,K> nb{};
        for(int i=0;i<b;++i)
            for(int j=0;j<b;++j)
                if(ev[stack[i]].need.has(used[j]))nb[i]|=1u<<j;
        for(unsigned s=1;s+1<(1u<<b);++s){
            unsigned u=0;
            for(unsigned m=s;m;m&=m-1)u|=nb[countr_zero(m)];
            if(popcount(u)<=popcount(s))return false;
        }
        return true;
    }

    void visit(int b,int h,const Mask& selected,const Mask& once,const Mask& avoid){
        ++nodes;
        int pivot=once.first();
        if(b==h){
            if(pivot<0&&strict_hall(b)){
                ++strict[b];
                cout<<"match";
                for(int j=0;j<h;++j)cout<<" "<<stack[j];
                cout<<"\n";
            }
            return;
        }
        const size_t saved=undo.size();
        // Scan anchors in increasing old-word order, as in the Python
        // traversal. This also fixes the order of exclusions between rows.
        Mask take=selected;
        for(int p=0;p<(pivot<0?b:1);++p){
            const int v=pivot<0?take.first():pivot;
            require(v>=0,"anchor");
            take.a[v/64]&=~(uint64_t(1)<<(v%64));
            const auto& row=rows[v];
            int stop=lower_bound(row.ids.begin(),row.ids.end(),root)-row.ids.begin();
            for(int j=0;j<stop;j+=32){
                uint32_t ok=row.fitting(j,limit-b,used.data(),b);
                if(stop-j<32)ok&=(1u<<(stop-j))-1;
                for(;ok;ok&=ok-1){
                    int id=row.ids[j+countr_zero(ok)];
                    if(excluded[id])continue;
                    const auto& e=ev[id];
                    if(e.need.meets(avoid)||e.avoid.meets(selected))continue;
                    bool allowed=true;
                    for(int t=0;t<h;++t)if(near_word[e.word][ev[stack[t]].word]){
                        allowed=false;break;
                    }
                    if(!allowed)continue;
                    int next=b;
                    for(int l=0;l<e.size;++l)if(!selected.has(e.vertex[l])){
                        require(next<limit,"filter");
                        used[next++]=e.vertex[l];
                    }
                    stack[h]=id;
                    visit(next,h+1,selected|e.need,once.update_once(e.need,selected),avoid|e.avoid);
                    excluded[id]=1;
                    undo.push_back(id);
                }
            }
        }
        while(undo.size()>saved){
            excluded[undo.back()]=0;
            undo.pop_back();
        }
    }

    void run(){
        int current=0;
        for(root=0;root<int(ev.size());++root){
            const auto& e=ev[root];
            if(current!=e.size || (root&8191)==0){
                current=e.size;
                cout<<"progress "<<current<<" "<<root<<" "<<nodes<<" "
                    <<chrono::duration<double>(Clock::now()-epoch).count()<<endl;
            }
            for(int j=0;j<e.size;++j)used[j]=e.vertex[j];
            stack[0]=root;
            visit(e.size,1,e.need,e.need,e.avoid);
            require(undo.empty(),"undo");
        }
        cout<<"done "<<ev.size()<<" "<<nodes;
        for(int j=2;j<=limit;++j)cout<<" "<<strict[j];
        cout<<endl;
    }
};

int main(int argc,char** argv){
    try{
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        require(argc==1||(argc==2&&string(argv[1])=="--check-old"),"argument");
        neighborhoods();
        Search s;
        s.load(argc==2);
        s.run();
    }catch(const exception& ex){
        cerr<<"error: "<<ex.what()<<endl;
        return 2;
    }
}
#endif
