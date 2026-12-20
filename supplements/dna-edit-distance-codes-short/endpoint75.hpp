#pragma once
#include "base75.hpp"
#include <omp.h>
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
template<int N,int D>struct Matrix{
    static constexpr int total=1<<(2*N);
    static constexpr int len=total/64;
    using B=Set<len>;
    vector<B> edge;
    string file="daten/d"+to_string(D)+"-"+to_string(N)+".bits";
    void build(int threads,bool refresh=false){
        edge.resize(total);
        ifstream in(file,ios::binary);
        if(!refresh&&in.read((char*)edge.data(),total*sizeof(B)))return;
        vector<Letters<N>> word;
        for(int i=0;i<total;++i)word.emplace_back(i);
        #pragma omp parallel for schedule(dynamic,16) num_threads(threads)
        for(int i=0;i<total;++i){
            for(int j=0;j<i;++j){
                unsigned h=i^j;
                if(popcount((h|(h>>1))&0x55555555u)<D)continue;
                if(edit(word[i],word[j])>=D)edge[i].set(j);
            }
        }
        for(int i=0;i<total;++i)edge[i].each([&](int j){if(j<i)edge[j].set(i);});
        ofstream out(file+".tmp",ios::binary);
        out.write((char*)edge.data(),total*sizeof(B));out.close();
        if(!out)throw runtime_error("Distanzmatrix");
        filesystem::rename(file+".tmp",file);
    }
};
