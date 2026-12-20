// Balanced hypothetical 24-word codes at distance five. Count feasible
// row and column pairs around a cell containing three words.
#include "endpoint75.hpp"
#include <immintrin.h>
#include <sstream>
#include <unistd.h>
namespace {
constexpr int N=4096, M=16384;
using Narrow=Set<64>;
using Wide=Set<256>;
using Tri=array<int,3>;
struct Corner{int b;Tri w;};
struct Stats {
    u64 taken=0,tries=0,stage1=0,stage2=0,stage3=0;
    u64 cells=0,rc=0,cc=0,rows=0,pairs=0,residue=0,feasible=0,maxRows=0,maxPairs=0;
    void add(const Stats& a){
        taken+=a.taken;tries+=a.tries;stage1+=a.stage1;stage2+=a.stage2;stage3+=a.stage3;
        cells+=a.cells;rc+=a.rc;cc+=a.cc;rows+=a.rows;pairs+=a.pairs;
        residue+=a.residue;feasible+=a.feasible;
        maxRows=max(maxRows,a.rows);maxPairs=max(maxPairs,a.pairs);
    }
};
static Matrix<7,5> g;
static thread_local array<int,24> example;
static bool direct=false;
static void found24(){
    array<int,4> count{};
    ostringstream msg;
    for(int i=0;i<24;++i){
        int w=example[i];
        if(w/4096!=i/6)throw runtime_error("prefix");
        ++count[w%4];
        msg<<codeword<7>(w)<<"\n";
        for(int j=0;j<i;++j)if(edit(Letters<7>(w),Letters<7>(example[j]))<5)throw runtime_error("distance");
    }
    for(int k:count)if(k!=6)throw runtime_error("suffix");
    #pragma omp critical(witness)
    {
        cout<<"WITNESS 24"<<endl<<msg.str()<<flush;
        ofstream out("laeufe/ecken51-"+to_string(getpid())+".txt");
        out<<msg.str();out.close();
        if(!out)throw runtime_error("witness write");
    }
    throw runtime_error("found a 24-word code");
}
static Narrow six[N],crossOK[2][N],notB[2];
static Set<16> five[1024];
static vector<array<int,1024>> maps[2];
static double startTime=omp_get_wtime();
static void must(bool b,const char* why){if(!b)throw runtime_error(why);}
static void initialize(int nt){
    g.build(nt);
    for(int w=0;w<N;++w){
        copy_n(g.edge[w].d,64,six[w].d);
        for(int b:{0,1}){
            if(w%4!=b)notB[b].set(w);
            for(int j=1024;j<N;++j)if(g.edge[w].test(4*j+b))crossOK[b][w].set(j);
        }
    }
    for(int i=0;i<1024;++i)
        for(int j=0;j<1024;++j)
            if(six[4*i].test(4*j))five[i].set(j);
    for(int b:{0,1}){
        array<int,4> p{0,1,2,3};
        do for(bool reverse:{false,true}){
            if(p[reverse?b:0]!=0||p[reverse?0:b]!=b)continue;
            auto& arr=maps[b].emplace_back();
            for(int x=0;x<1024;++x){
                int y=0;
                for(int j=0;j<5;++j)y=4*y+p[x>>(2*(reverse?j:4-j))&3];
                arr[x]=y;
            }
        }while(next_permutation(p.begin(),p.end()));
        must(maps[b].size()==(b?4:12),"stabilizer");
    }
}
static bool first(int b,const Tri &a){
    for(auto& f:maps[b]){
        Tri v{f[a[0]],f[a[1]],f[a[2]]};
        sort(v.begin(),v.end());
        if(v<a)return false;
    }
    return true;
}
static vector<Corner> corners(){
    vector<Corner> result;
    u64 raw=0;
    for(int x=0;x<1024;++x)
        five[x].each([&](int y){
            if(y<=x)return;
            (five[x]&five[y]).each([&](int z){
                if(z<=y)return;
                ++raw;
                for(int b:{0,1}){
                    Tri a{x,y,z};
                    if(first(b,a))result.push_back({b,{4*x+b,4*y+b,4*z+b}});
                }
            });
        });
    cout<<"inner triples "<<raw<<" canonical anchored triples "<<result.size()<<" time "<<omp_get_wtime()-startTime<<endl;
    return result;
}
template<class F> void triples(Narrow v,F callback){
    for(int a;(a=v.first())>=0;){
        v.del(a);
        auto p=v&six[a];
        for(int b;(b=p.first())>=0;){
            p.del(b);
            (p&six[b]).each([&](int c){callback(Tri{a,b,c});});
        }
    }
}
using Rows=array<Narrow,4>;
using Heights=array<int,4>;
static constexpr u64 repeat4=0x1111111111111111ULL;
static void complete(const Rows&,unsigned,Heights&,const Heights&,Stats&);
static void takeRow(int r,int need,int n,array<int,6> &seq,Narrow pool,
                    const Rows& v,unsigned rest,Heights& heights,const Heights& want,Stats &s){
    ++s.tries;
    if(!need){
        for(int j=0;j<n;++j)example.at(6*r+6-n+j)=4096*r+seq.at(j);
        if(!rest){
            for(int t:heights)must(t==0,"column balance");
            ++s.stage3;
            found24();
            return;
        }
        if(popcount(rest)==2)++s.stage1;
        else ++s.stage2;
        Rows w=v;
        u64 allowed=0;
        for(int j=0;j<4;++j)if(heights[j])allowed|=repeat4<<j;
        for(unsigned b=rest;b;b&=b-1){
            int k=countr_zero(b);
            for(int j=0;j<64;++j)w[k].d[j]&=allowed;
            for(int i=0;i<n;++i){
                auto& vtx=g.edge[4096*r+seq.at(i)];
                for(int j=0;j<64;++j)w[k].d[j]&=vtx.d[64*k+j];
            }
            if(w[k].size()<want[k])return;
        }
        complete(w,rest,heights,want,s);
        return;
    }
    int left=pool.size();
    if(left<need)return;
    for(int u;(u=pool.first())>=0;){
        pool.del(u);
        int h=u%4;
        if(heights[h]){
            seq.at(n)=u;--heights[h];
            takeRow(r,need-1,n+1,seq,pool&six[u],v,rest,heights,want,s);
            ++heights[h];
        }
        if(--left<need)break;
    }
}
// Feasibility filters only. A positive result is checked by the
// uncompressed extension routine as well.
static bool clique64(const u64* lower,u64 live,int need){
    if(need<=1)return need==0||live;
    while(popcount(live)>=need){
        int j=63-countl_zero(live);
        if(clique64(lower,live&lower[j],need-1))return true;
        live^=1ull<<j;
    }
    return false;
}
static bool cliqueTest(const Narrow &pool,int need){
    int n=pool.size();
    if(n>64)return true;
    u64 earlier[64];
    int used=0;
    int cells[64],shift[64]={},m=0;
    for(int q=0;q<64;++q)if(pool.d[q]){
        for(u64 w=pool.d[q];w;w&=w-1){
            int x=64*q+countr_zero(w);
            u64 a=0;
            for(int k=0;k<m;++k){
                int j=cells[k];
                a|=_pext_u64(six[x].d[j],pool.d[j])<<shift[k];
            }
            if(pool.d[q]!=w)
                a|=_pext_u64(six[x].d[q],pool.d[q]^w)<<shift[m];
            earlier[used++]=a;
            if(popcount(a)>=need-1 && clique64(earlier,a,need-1))return true;
        }
        cells[m++]=q;
        if(m<64)shift[m]=used;
    }
    return false;
}
using Both=unsigned __int128;
static int total128(Both x){return popcount(u64(x))+popcount(u64(x>>64));}
static bool clique128(const Both* lower,Both live,int need){
    if(need<=1)return need==0||live;
    while(total128(live)>=need){
        int j=(live>>64)?127-countl_zero(u64(live>>64)):63-countl_zero(u64(live));
        if(clique128(lower,live&lower[j],need-1))return true;
        live^=Both(1)<<j;
    }
    return false;
}
static bool cliqueTestWide(const Narrow &pool,int need){
    int n=pool.size();
    if(n<=64)return cliqueTest(pool,need);
    if(n>128)return true;
    Both earlier[128];
    int used=0,cells[64],shift[64]={},m=0;
    for(int q=0;q<64;++q)if(pool.d[q]){
        for(u64 w=pool.d[q];w;w&=w-1){
            int x=64*q+countr_zero(w);
            Both a=0;
            for(int k=0;k<m;++k){
                int j=cells[k];
                a|=Both(_pext_u64(six[x].d[j],pool.d[j]))<<shift[k];
            }
            if(pool.d[q]!=w)
                a|=Both(_pext_u64(six[x].d[q],pool.d[q]^w))<<shift[m];
            earlier[used++]=a;
            if(total128(a)>=need-1 && clique128(earlier,a,need-1))return true;
        }
        cells[m++]=q;
        if(m<64)shift[m]=used;
    }
    return false;
}
static void complete(const Rows &v,unsigned avail,Heights& heights,const Heights &want,Stats &s){
    int r=-1,score=100000;
    for(unsigned b=avail;b;b&=b-1){
        int k=countr_zero(b),n=v[k].size();
        if(n<want[k])return;
        int merit=(n*12)/(want[k]*want[k]);
        if(merit<score){score=merit;r=k;}
    }
    must(r>=1,"next row");
    if(!direct && avail==14 && !cliqueTestWide(v[r],want[r]))return;
    array<int,6> seq{};
    takeRow(r,want[r],0,seq,v[r],v,avail^(1u<<r),heights,want,s);
}
static Stats investigate(const Corner &cell){
    auto [b,w]=cell;
    Stats s; s.cells=1;
    auto r=notB[b];
    Narrow c;
    for(int j=16;j<64;++j)c.d[j]=~0ULL;
    Wide all=g.edge[w[0]];
    for(int v:w){
        r.intersect(six[v]);
        c.intersect(six[v/4]);
        all.intersect(g.edge[v]);
    }
    s.rc=r.size();s.cc=c.size();
    if(s.rc<3||s.cc<3)return s;
    triples(r,[&](Tri R){
        ++s.rows;
        auto d=c;
        for(int v:R)d.intersect(crossOK[b][v]);
        if(d.size()<3)return;
        auto p=all;
        for(int v:R)p.intersect(g.edge[v]);
        triples(d,[&](Tri C){
            ++s.pairs;
            ++s.taken;
            auto remain=p;
            for(int v:C)remain.intersect(g.edge[4*v+b]);
            Rows pool;
            Heights need{0,6,6,6},ht{6,6,6,6};
            ht[b]=0;
            for(int x:C)--need[x/1024];
            for(int x:R)--ht[x%4];
            int size=0;
            bool ok=true;
            for(int i=1;i<4;++i){
                int q=0;
                for(int j=64*i;j<64*(i+1);++j)q+=popcount(remain.d[j]&~(0x1111111111111111ULL<<b));
                for(int j=0;j<64;++j)
                    pool[i].d[j]=remain.d[64*i+j]&~(repeat4<<b);
                int want=6;
                for(int v:C)want-=v/1024==i;
                if(q<want)ok=false;
                size+=q;
            }
            s.residue+=size;
            s.feasible+=ok;
            if(ok){
                for(int j=0;j<3;++j){example[j]=w[j];example[j+3]=R[j];}
                int pos[4]={};
                for(int x:C){
                    int t=x/1024;
                    example.at(6*t+pos[t]++)=4*x+b;
                }
                complete(pool,14,ht,need,s);
            }
        });
    });
    return s;
}
}
namespace {
using Counts=array<u64,8>;
constexpr int blocks=8192;
static Counts compact(const Stats &a){
    return {a.cells,a.rc,a.cc,a.rows,a.pairs,a.residue,a.feasible,a.stage1};
}
static string encode(int b,const Counts& a){
    ostringstream stream;
    stream<<"51 "<<blocks<<" "<<b;
    for(auto x:a)stream<<" "<<x;
    u64 sum=0;
    for(unsigned char c:stream.str())sum=sum*257+c+1;
    return stream.str()+" "+to_string(sum)+"\n";
}
static Counts readfile(const string &fn,int b,int n){
    ifstream f(fn);
    string s;
    getline(f,s);
    must(bool(f)&&f.peek()==EOF,"short block");
    istringstream parser(s);
    int h,l,i;parser>>h>>l>>i;
    Counts data;
    for(auto &x:data)parser>>x;
    must(bool(parser)&&s+"\n"==encode(b,data),"checksum");
    must(int(data[0])==n,"corner count");
    return data;
}
static void verifyGraph(int nt){
    vector<Letters<7>> words;
    for(int i=0;i<M;++i)words.emplace_back(i);
    u64 pairs=0;
    #pragma omp parallel for schedule(dynamic,16) num_threads(nt) reduction(+:pairs)
    for(int i=0;i<M;++i){
        must(!g.edge[i].test(i),"diagonal");
        for(int j=0;j<i;++j){
            bool ok=edit(words[i],words[j])>=5;
            must(ok==g.edge[i].test(j)&&ok==g.edge[j].test(i),"bad matrix");
            ++pairs;
        }
    }
    cout<<"Verified distance pairs "<<pairs<<endl;
}
}
int main(int argc,char** argv){
    must(argc==5,"threads mode first last");
    int nt=stoi(argv[1]),a=stoi(argv[3]),z=stoi(argv[4]);
    string op=argv[2];
    must(nt>=1&&nt<=24&&min(a,z)>=0&&max(a,z)<blocks,"input");
    initialize(nt);
    if(op=="graph"){verifyGraph(nt);return 0;}
    auto cases=corners();
    must(cases.size()==56595,"corner classes");
    if(op=="sample"||op=="plain"){
        direct=op=="plain";
        Stats total;
        for(int i=0;i<int(cases.size());i+=8000)total.add(investigate(cases[i]));
        cout<<"sample";
        for(auto x:compact(total))cout<<" "<<x;
        cout<<" second "<<total.stage2<<" time "<<omp_get_wtime()-startTime
            <<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
        return 0;
    }
    direct=op=="audit";
    must(direct||op=="fill","mode");
    string folder="laeufe/ecken51-8192";
    filesystem::create_directories(folder);
    Counts sum{};
    int done=0,loaded=0,n=abs(z-a)+1;
    #pragma omp parallel for schedule(dynamic,1) num_threads(nt)
    for(int j=0;j<n;++j){
        int b=a+(a<=z?j:-j);
        string file=folder+"/b"+to_string(b)+".part";
        bool old=filesystem::exists(file);
        int expected=(int(cases.size())+blocks-1-b)/blocks;
        Counts data{};
        if(!old||direct){
            Stats t;
            for(int i=b;i<int(cases.size());i+=blocks)t.add(investigate(cases[i]));
            data=compact(t);
            must(int(data[0])==expected&&t.pairs==t.taken,"incomplete case");
            if(!old&&!direct){
                string tmp=file+".tmp"+to_string(getpid());
                ofstream out(tmp);out<<encode(b,data);out.close();
                must(bool(out),"write");
                error_code ec;
                filesystem::create_hard_link(tmp,file,ec);
                must(!ec||ec==errc::file_exists,"publish");
                filesystem::remove(tmp);
            }
        }
        auto got=readfile(file,b,expected);
        if(!old||direct)must(got==data,"comparison");
        #pragma omp critical(progress)
        {
            for(int i=0;i<8;++i)sum[i]+=got[i];
            ++done;loaded+=old;
            if(done<=3||done%32==0||done==n){
                cout<<"done="<<done<<"/"<<n<<" b="<<b<<" loaded="<<loaded<<" counters";
                for(auto x:sum)cout<<" "<<x;
                cout<<" time "<<omp_get_wtime()-startTime<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
            }
        }
    }
    must(done==n,"incomplete range");
    if(n==blocks)cout<<"No balanced code of size 24 with three words in one endpoint cell"<<endl;
    return 0;
}
