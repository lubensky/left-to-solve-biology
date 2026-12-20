#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
#include <immintrin.h>
using namespace std;
using u64=uint64_t;
struct RNG {
    u64 x;
    explicit RNG(u64 s):x(1+2*s) {for(int i=0;i<10;++i)next();}
    u64 next(){ x^=x>>12; x^=x<<25; x^=x>>27; return x*0x2545f4914f6cdd1dULL; }
    int operator()(int n) {return ((next()>>32)*n)>>32;}
    double unit(){return (next()>>11)*0x1p-53;}
    template<class V> void shuffle(V& v){for(int i=(int)v.size()-1;i>0;--i)swap(v[i],v[(*this)(i+1)]);}
};
int rev(int x) {int y=0; for(int j=0;j<6;++j) y=y*4+((x>>(2*j))&3);return y;}
int perm(int x,const string& p){int v=0; for(int j=0;j<6;++j)v|=(p[(x>>(2*j))&3]-'0')<<(2*j);return v;}
string word(int x) {string w(6,'0'); for(int i=5;i>=0;--i) w[i]+=x&3,x>>=2;return w;}
vector<int> readfile(string path){
    ifstream f(path); if(!f)throw runtime_error("Kann "+path+" nicht öffnen");
    vector<int> out; string w;
    while(f>>w){if(w.size()!=6||w.find_first_not_of("0123")!=string::npos)throw runtime_error("Ungültiges Wort");
        out.push_back(stoi(w,nullptr,4));}
    sort(out.begin(),out.end());
    if(adjacent_find(out.begin(),out.end())!=out.end())throw runtime_error("Duplikat");
    return out;
}
static u64 graph[4096][64];
bool adj(int a,int b){return (graph[a][b>>6]>>(b&63))&1;}
void init_graph(){
    ifstream f("daten/graph.bits",ios::binary);
    if(!f.read((char*)graph,sizeof(graph)))throw runtime_error("daten/graph.bits");
    int n=0;
    for(int i=0;i<4096;i++){
        for(u64 x:graph[i])n+=popcount(x);
        if(adj(i,i))throw runtime_error("Schleife");
    }
    if(n!=784716)throw runtime_error("Fehlerhafte Kantenzahl");
}
bool valid(vector<int> a){
    sort(a.begin(),a.end());
    for(int i=0;i<(int)a.size();i++)for(int j=0;j<i;j++)
        if(a[i]==a[j]||adj(a[i],a[j]))return false;
    return true;
}
void save(string path,vector<int> a) {
    if(!valid(a))throw runtime_error("Abstandsfehler");
    sort(a.begin(),a.end());
    ofstream f(path+".tmp");
    for(int x:a)f<<word(x)<<'\n';
    f.close(); if(!f)throw runtime_error("Schreibfehler");
    filesystem::rename(path+".tmp",path);
}
double elapsed(){
    using namespace std::chrono;
    static auto t0=steady_clock::now();
    return duration<double>(steady_clock::now()-t0).count();
}
struct Orbits{
    vector<vector<int>> orbit;
    vector<int> which;
    int n,weight;
    explicit Orbits(string mode){
        vector<string> gens;
        if(mode=="V4")gens={"1032","2301"};
        else if(mode=="C4")gens={"1230"};
        else if(mode=="C4R")gens={"1230R"};
        else if(mode=="C2")gens={"1032"};
        else if(mode=="R")gens={"0123R"};
        else if(mode=="X")gens={"1032R"};
        else if(mode=="raw"){}
        else throw runtime_error("Unbekannte Gruppe "+mode);
        which.assign(4096,-1); weight=1;
        for(int i=0;i<4096;i++)if(which[i]==-1){
            vector<int> a={i};
            for(int j=0;j<(int)a.size();j++) for(const auto& g:gens){
                int y=perm(a[j],g);
                if(g.size()==5)y=rev(y);
                if(find(a.begin(),a.end(),y)==a.end())a.push_back(y);
            }
            int v=valid(a)?(int)orbit.size():-2;
            for(int x:a)which[x]=v;
            if(v>=0){orbit.push_back(a); weight=max(weight,(int)a.size());}
        }
        n=(int)orbit.size();
    }
    vector<int> expand(const vector<int>& a) const {
        vector<int> b;
        for(int i:a)b.insert(b.end(),orbit[i].begin(),orbit[i].end());
        sort(b.begin(),b.end());
        return b;
    }
    vector<int> contract(const vector<int>& a) const {
        vector<int> r;
        for(int i:a)if(which[i]>=0&&orbit[which[i]][0]==i)r.push_back(which[i]);
        if(expand(r)!=a)throw runtime_error("Startcode ist nicht invariant");
        return r;
    }
    bool edge(int i,int j)const{for(int w:orbit[j])if(adj(orbit[i][0],w))return true;return false;}
};
