// Compare seven-word prefix groups to a second prefix. Across groups
// the six-letter tails must have edit distance at least four.
#define main archived_sieben75_main
#include "seven75.cpp"
#undef main
#include <atomic>
namespace {
static Mask graph4[N];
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

static void setup(int nt){
    initialize(nt);
    vector<Letters<6>> words;
    for(int w=0;w<N;++w)words.emplace_back(w);
    #pragma omp parallel for schedule(dynamic,8) num_threads(nt)
    for(int u=0;u<N;++u)for(int v=0;v<N;++v)
        if(edit(words[u],words[v])>=4)graph4[u].set(v);
    big_graph(nt);
}
struct Count{
    u64 groups=0,vertices=0,rows=0,fits=0,remaining=0,root=0;
    Count& operator+=(const Count& c){
        groups+=c.groups;vertices+=c.vertices;rows+=c.rows;fits+=c.fits;
        remaining+=c.remaining;root+=c.root;return *this;
    }
    string str()const{
        return to_string(groups)+" "+to_string(vertices)+" "+to_string(rows)+" "+to_string(fits)
            +" "+to_string(remaining)+" "+to_string(root);
    }
};
struct Query: Count{
    int goal=0,need=0;
    Code first{};
    int v[7]{},code[25]{};
    bool found=false;
    bool complete(Wide p,int left){
        ++remaining;
        if(left==0)return true;
        int n=p.size();
        for(int i=0;i<256&&n>=left;++i)while(p.d[i]&&n>=left){
            int x=64*i+countr_zero(p.d[i]);
            p.del(x);--n;
            code[goal-left]=x;
            if(complete(p&graph7[x],left-1))return true;
        }
        return false;
    }

    bool try_pair(int rev,int a,int b){
        for(int i=0;i<7;++i)code[i]=a*N+image[rev][first[i]];
        for(int j=0;j<need;++j){
            int x=b*N+image[rev][v[j]];
            for(int i=0;i<7;++i)if(!graph7[code[i]].test(x))return false;
            code[7+j]=x;
        }
        ++fits;
        Wide live=graph7[code[0]];
        for(int j=1;j<7+need;++j)live.intersect(graph7[code[j]]);
        int left=goal-7-need;
        if(live.size()<left)return false;
        ++root;
        return complete(live,left);
    }
    void finish(){
        ++rows;
        for(int rev=0;rev<2;++rev)for(int a=0;a<4;++a)for(int b=0;b<4;++b)
            if(a!=b&&try_pair(rev,a,b)){found=true;return;}
    }
    template<int L>
    void extend(const Set<L>* edge,const int* words,Set<L> p,int t){
        if(t+1==need){
            p.each([&](int i){if(!found){v[t]=words[i];finish();}});
            return;
        }
        int left=p.size();
        for(int j=0;j<L && left>=need-t && !found;++j){
            while(p.d[j] && left>=need-t && !found){
                int i=64*j+countr_zero(p.d[j]);
                p.del(i);--left;
                v[t]=words[i];
                extend<L>(edge,words,p&edge[i],t+1);
            }
        }
    }
    // At most need-t-1 independent color classes can never cover
    // a full completion. Split on the first uncolored vertex.
    template<int L>
    void better(const Set<L>* edge,const int* words,Set<L> p,int t){
        if(t+1==need){
            p.each([&](int i){if(!found){v[t]=words[i];finish();}});
            return;
        }
        int left=p.size();
        if(left<need-t)return;
        Set<L> rest=p;
        for(int c=1;c<need-t;++c){
            Set<L> can=rest;
            for(int i=0;i<L;++i)while(can.d[i]){
                int w=64*i+countr_zero(can.d[i]);
                rest.del(w);can.del(w);
                for(int j=i;j<L;++j)can.d[j]&=~edge[w].d[j];
            }
            if(!rest.any())return;
        }
        for(int j=0;j<L && left>=need-t && !found;++j){
            while(rest.d[j] && left>=need-t && !found){
                int i=64*j+countr_zero(rest.d[j]);
                p.del(i);rest.del(i);--left;
                v[t]=words[i];
                better<L>(edge,words,p&edge[i],t+1);
            }
        }
    }
    template<int L>
    void compact(const Mask& choices){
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
        better<L>(edge.data(),words.data(),all,0);
    }

    void process(const Code& c,bool direct){
        first=c;++groups;
        Mask p=graph4[c[0]];
        for(int i=1;i<7;++i)p.intersect(graph4[c[i]]);
        int n=p.size();vertices+=n;
        if(n<need)return;
        if(direct){
            static const auto ids=[](){array<int,N> a;iota(a.begin(),a.end(),0);return a;}();
            extend<64>(graph6,ids.data(),p,0);
        }else if(n<=128)compact<2>(p);
        else if(n<=256)compact<4>(p);
        else if(n<=512)compact<8>(p);
        else if(n<=768)compact<12>(p);
        else if(n<=1024)compact<16>(p);
        else if(n<=1536)compact<24>(p);
        else if(n<=2048)compact<32>(p);
        else compact<64>(p);
    }

};
}
int main(int argc,char** argv){
    if(argc!=8)return 2;
    int nt=stoi(argv[1]),goal=stoi(argv[2]),a=stoi(argv[3]),z=stoi(argv[4]),stride=stoi(argv[5]);
    string name=argv[6],mode=argv[7];
    insist(nt>0&&nt<=32&&goal>=20&&goal<=24&&a>=0&&a<=z&&z<8192&&stride>=1,"args");
    insist(!name.empty()&&name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789")==string::npos,"name");
    insist((mode=="fill"&&stride==1)||mode=="probe"||mode=="compare","mode");
    setup(nt);
    cout<<"goal="<<goal<<" stride="<<stride<<" mode="<<mode<<" matrix="<<omp_get_wtime()-starttime<<endl;
    string dir="laeufe/quer75-"+to_string(goal);
    if(mode=="fill")fs::create_directories(dir);
    atomic<bool> found=false;
    int seen=0,old=0;
    Count total;
    #pragma omp parallel for schedule(dynamic,1) num_threads(nt)
    for(int b=z;b>=a;--b){
        if(found.load())continue;
        string file=dir+"/b"+to_string(b)+".part";
        bool cached=mode=="fill"&&fs::exists(file);
        Query q;q.goal=goal;q.need=(goal-7+2)/3;
        if(!cached){
            string path="laeufe/sieben75-8192/b"+to_string(b)+".part";
            istringstream in(content(path));
            int u,n,pairs,amount;u64 r[8];
            in>>u>>n>>pairs;
            for(int i=2;i<=7;++i)in>>r[i];
            in>>amount;
            insist(bool(in)&&u==b&&n==8192&&pairs==65361&&r[2]==u64((65361+8191-b)/8192)&&
                0<=amount&&u64(amount)<=r[7],"block");
            Query ref;ref.goal=goal;ref.need=q.need;
            for(int k=0;k<amount&&!found;++k){
                Code c;
                for(int& w:c){in>>w;insist(bool(in)&&w>=0&&w<N,"input");}
                if(k%stride!=0)continue;
                q.process(c,false);
                if(mode=="compare"){
                    ref.process(c,true);
                    insist(q.found==ref.found&&(q.found||q.str()==ref.str()),"compression");
                }
                if(q.found&&!found.exchange(true)){
                    string save="funde75/sieben-"+name+"-"+to_string(goal)+".txt";
                    insist(!fs::exists(save),"new file");
                    ofstream out(save);
                    for(int i=0;i<goal;++i){
                        for(int j=0;j<i;++j)insist(edit(Letters<7>(q.code[i]),Letters<7>(q.code[j]))>=5,"witness");
                        out<<codeword<7>(q.code[i])<<"\n";
                    }
                    out.close();insist(bool(out),"write");
                    cout<<"FOUND "<<goal<<" "<<save<<endl;
                }
            }
            if(found.load())continue;
            in>>ws;insist(in.eof()&&q.groups==u64((amount+stride-1)/stride),"input end");
            if(mode=="fill"){
                string temp=file+".tmp"+to_string(getpid());
                string data=to_string(b)+" "+to_string(goal)+" "+q.str()+"\n";
                ofstream out(temp);out<<data;out.close();insist(bool(out),"block write");
                error_code ec;
                fs::create_hard_link(temp,file,ec);
                insist(!ec||ec==errc::file_exists,"publish");fs::remove(temp);
                insist(content(file)==data,"verify");
            }
        }
        #pragma omp critical(report)
        {
            ++seen;old+=cached;total+=q;
            if(seen<=3||seen%16==0||seen==z-a+1)
                cout<<"done="<<seen<<"/"<<(z-a+1)<<" old="<<old<<" counts="<<total.str()
                    <<" elapsed="<<omp_get_wtime()-starttime<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
    insist(found||seen==z-a+1,"unfinished");
    cout<<"goal="<<goal<<" found="<<found<<" counts="<<total.str()<<endl;
}
