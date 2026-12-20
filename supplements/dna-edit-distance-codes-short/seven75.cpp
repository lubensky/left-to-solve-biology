// Enumerate the seven-word first-letter groups for distance five.
// Every group here consists of words of length six. A common prefix cancels.
#include "endpoint75.hpp"
#include <sstream>
#include <map>
#include <unistd.h>
namespace fs=std::filesystem;
namespace {
constexpr int N=4096;
using Code=array<int,7>;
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
        for(int i=0;i<7;++i)y[i]=g[c[i]];
        sort(y.begin(),y.end());
        if(y<c)return false;
    }
    return true;
}
struct Record{
    array<u64,8> visits{};
    vector<Code> codes;
    void finish(const Code& c){
        if(!canonical(c))return;
        for(int i=1;i<7;++i){
            for(int j=0;j<i;++j)insist(c[j]<c[i]&&graph6[c[j]].test(c[i]),"clique");
        }
        codes.push_back(c);
    }
    // Entries of p are positions in the ascending list of common
    // neighbours. As each is selected, remove it for later branches.
    template<int L>
    void extend(const Set<L>* edge,const int* words,Set<L> p,Code& c,int t){
        int left=p.size();
        if(t==6){
            visits[7]+=left;
            p.each([&](int i){c[6]=words[i];finish(c);});
            return;
        }
        int need=7-t;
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
        if(n<5)return;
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
static string encode(int b,int blocks,int total,const Record& r){
    ostringstream s;
    s<<b<<" "<<blocks<<" "<<total;
    for(int i=2;i<=7;++i)s<<" "<<r.visits[i];
    s<<" "<<r.codes.size()<<"\n";
    for(auto& c:r.codes){
        for(int i=0;i<7;++i)s<<(i?" ":"")<<c[i];
        s<<"\n";
    }
    return s.str();
}
static string content(const string& filename){
    ifstream f(filename);insist(bool(f),"read");
    ostringstream s;s<<f.rdbuf();return s.str();
}
}
int main(int argc,char** argv){
    if(argc!=6){cerr<<"threads blocks begin end probe|fill|audit\n";return 2;}
    int nt=stoi(argv[1]),blocks=stoi(argv[2]),a=stoi(argv[3]),z=stoi(argv[4]);
    string mode=argv[5];
    insist(nt>0&&nt<=64&&blocks>0&&blocks<=65536&&0<=a&&a<=z&&z<blocks,"input");
    insist(mode=="audit"||mode=="probe"||mode=="fill","mode");
    initialize(nt);
    vector<pair<int,int>> pairs;
    int roots=0;
    for(int u=0;u<N;++u)if(u==low[u]){
        ++roots;
        for(int v=u+1;v<N;++v)if(first_two(u,v))pairs.emplace_back(u,v);
    }
    cout<<"first "<<roots<<" pairs "<<pairs.size()<<" seconds "<<omp_get_wtime()-starttime<<endl;
    const string dir="laeufe/sieben75-"+to_string(blocks);
    if(mode=="fill")fs::create_directories(dir);
    int seen=0,existing=0;u64 raw=0,kept=0,queries=0;
    #pragma omp parallel for schedule(dynamic,1) num_threads(nt)
    for(int b=a;b<=z;++b){
        auto search=[&](Record& r,bool direct){
            for(int i=b;i<int(pairs.size());i+=blocks)r.process(pairs[i].first,pairs[i].second,direct);
        };
        string file=dir+"/b"+to_string(b)+".part";
        bool old=mode=="fill"&&fs::exists(file);
        Record r;
        if(!old){
            search(r,false);
            string data=encode(b,blocks,pairs.size(),r);
            if(mode=="probe"||mode=="audit"){
                Record reference;
                search(reference,true);
                insist(data==encode(b,blocks,pairs.size(),reference),"direct comparison");
            }
            if(mode=="audit")insist(data==content(file),"disk comparison");
            if(mode=="fill"){
                string temp=file+".tmp"+to_string(getpid());
                ofstream stream(temp);stream<<data;stream.close();insist(bool(stream),"write");
                error_code ec;
                fs::create_hard_link(temp,file,ec);
                insist(!ec||ec==errc::file_exists,"publish");
                fs::remove(temp);
                insist(content(file)==data,"reread");
            }
        }
        #pragma omp critical(report)
        {
            ++seen;existing+=old;raw+=r.visits[7];kept+=r.codes.size();queries+=r.visits[2];
            if(seen<=2||seen%64==0||seen==z-a+1)
                cout<<"done="<<seen<<"/"<<(z-a+1)<<" loaded="<<existing<<" new_pairs="<<queries<<" raw="<<raw
                    <<" classes="<<kept<<" seconds="<<omp_get_wtime()-starttime<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
    insist(seen==z-a+1,"unfinished");
    return 0;
}
