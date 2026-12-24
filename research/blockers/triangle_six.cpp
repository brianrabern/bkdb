// Six triangles, one defect. Compile as C++17 with assertions enabled.
// Remove redundant copies of good rows, name each port by its initial
// color, and write the defect as A0 B1 C2. See TRIANGLE_PINS.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error The witness checks require assertions
#endif

namespace {
constexpr int n = 6, ports = 3*n, count = 420, states = 46656; // 20*21, 6^6
using Color = std::array<int,ports>;
using Row = std::array<int,3>;
using Bits = std::uint64_t;
struct Mask {
    Bits word[(count+63)/64]{};
    void set(int i) { word[i/64] |= Bits(1)<<(i%64); }
    void clear(int i) { word[i/64] &= ~(Bits(1)<<(i%64)); }
    bool has(int i) const { return word[i/64]>>(i%64)&1; }
    int size() const {
        int a=0;
        for (auto i:word) a+=__builtin_popcountll(i);
        return a;
    }
    bool any() const {
        Bits a=0;
        for (auto i:word) a|=i;
        return a!=0;
    }
    int first() const {
        for (int i=0; i<int(std::size(word)); ++i)
            if (word[i]) return i*64+__builtin_ctzll(word[i]);
        return -1;
    }
    Mask operator&(const Mask &b) const {
        Mask r;
        for (int i=0; i<int(std::size(word)); ++i) r.word[i]=word[i]&b.word[i];
        return r;
    }
    Mask operator|(const Mask &b) const {
        Mask r;
        for (int i=0; i<int(std::size(word)); ++i) r.word[i]=word[i]|b.word[i];
        return r;
    }
    Mask minus(const Mask &b) const {
        Mask r;
        for (int i=0; i<int(std::size(word)); ++i) r.word[i]=word[i]&~b.word[i];
        return r;
    }
};

std::vector<Row> rows;
constexpr Row defect{0,4,8};
int index3[ports][ports][ports], degree[ports], chosen[2*n];
Mask uses[ports], bad[states], initial;
Color color[states];
int turn[states][3][1<<n];
Bits visited[states], nodes;
int queue[states], parent[states], depth[states], longest;
std::vector<std::array<int,count>> sym;

bool rainbow(const Color &a, Row r) {
    auto [u,v,w]=r;
    return a[u]!=a[v] && a[u]!=a[w] && a[v]!=a[w];
}

int encode(const Color &a) {
    int x=0;
    for (int i=ports-3; i>=0; i-=3) x=x*6+2*a[i]+(a[i+1]>a[i+2]);
    return x;
}

void setup() {
    for (int i=0; i<ports; ++i)
        for (int j=(i/3+1)*3; j<ports; ++j)
            for (int k=(j/3+1)*3; k<ports; ++k)
                if (i%3==j%3 || j%3==k%3 || i%3==k%3) {
                    int id=rows.size();
                    rows.push_back({i,j,k});
                    index3[i][j][k]=id;
                    initial.set(id);
                    for (int p:{i,j,k}) uses[p].set(id);
                }
    assert(rows.size()==count);
    for (int i=0; i<states; ++i) {
        auto &a=color[i];
        int d=i;
        for (int g=0; g<ports; g+=3) {
            a[g]=d%6/2;
            a[g+1]=(a[g]+1)%3;
            a[g+2]=(a[g]+2)%3;
            if ((a[g+1]>a[g+2])!=(d%2)) std::swap(a[g+1],a[g+2]);
            d/=6;
        }
        assert(encode(a)==i);
        for (int j=0; j<count; ++j) if (rainbow(a,rows[j])) bad[i].set(j);
        for (int z=0; z<3; ++z)
            for (int b=1; b<(1<<n); ++b) {
                Color c=a;
                for (int j=0; j<ports; ++j)
                    if ((b>>(j/3)&1) && c[j]!=z) c[j]=3-z-c[j];
                turn[i][z][b]=encode(c);
            }
    }
    for (int i=0; i<ports; ++i) assert(color[0][i]==i%3);
    for (int p:defect) degree[p]=1;
}

// Simultaneously permute A,B,C and the color names, independently D,E,F.
void symmetry() {
    std::array<int,n> g{0,1,2,3,4,5};
    do {
        do {
            std::array<int,count> gen;
            Mask seen;
            for (int i=0; i<count; ++i) {
                Row t=rows[i];
                for (int &p:t) p=3*g[p/3]+g[p%3];
                std::sort(t.begin(),t.end());
                gen[i]=index3[t[0]][t[1]][t[2]];
                assert(rows[gen[i]]==t);
                seen.set(gen[i]);
            }
            assert(seen.size()==count);
            sym.push_back(gen);
        } while (std::next_permutation(g.begin()+3,g.end()));
    } while (std::next_permutation(g.begin(),g.begin()+3));
    assert(sym.size()==36);
    for (int i=0; i<count; ++i) assert(sym[0][i]==i);
}

void show(int d) {
    std::cout<<"A0B1C2";
    for (int i=0; i<d; ++i) {
        std::cout<<" ";
        for (int p:rows[chosen[i]]) std::cout<<char('A'+p/3)<<p%3;
    }
    std::cout<<std::endl;
}

// Return all available rows that spoil the selected witness at any step.
Mask witness(int d, const Mask &available) {
    int end=1;
    queue[0]=0;
    visited[0]=nodes;
    parent[0]=-1;
    depth[0]=0;
    for (int first=0; first<end; ++first) {
        int id=queue[first];
        const auto &a=color[id];
        assert(a[0]==0 && a[4]==1 && a[8]==2);
        int cc[3][n];
        for (auto &c:cc) for (int j=0; j<n; ++j) c[j]=1<<j;
        for (int j=0; j<d; ++j) {
            auto [u,v,w]=rows[chosen[j]];
            if (a[u]==a[v] && a[v]==a[w]) continue;
            if (a[u]==a[w]) std::swap(v,w);
            else if (a[v]==a[w]) std::swap(u,w);
            assert(a[u]==a[v] && a[v]!=a[w]);
            auto &c=cc[a[w]];
            int both=c[u/3]|c[v/3];
            for (auto &x:c) if (x&both) x=both;
        }
        int best=count+1, final=-1;
        Mask result;
        for (int z=0; z<3; ++z) {
            int b=cc[z][(z+1)%3], c=cc[z][(z+2)%3];
            if (b==c) continue;
            for (int h:{b,c}) {
                int other=turn[id][z][h];
                Mask m=available&bad[other];
                int k=m.size();
                if (k<best) { best=k; result=m; final=other; }
            }
        }
        if (final>=0) {
            if (depth[first]+1>longest) {
                longest=depth[first]+1;
                std::cout<<"depth "<<longest<<" ";
                show(d);
            }
            assert(!rainbow(color[final],defect));
            for (int j=0; j<d; ++j) assert(!rainbow(color[final],rows[chosen[j]]));
            // Intermediate states were checked when their cc was built.
            for (int j=first; j>0; j=parent[j]) result=result|(available&bad[queue[j]]);
            return result;
        }
        for (int z=0; z<3; ++z) {
            int seen=cc[z][(z+1)%3];
            for (int g=0; g<n; ++g) {
                int b=cc[z][g];
                if (b&seen) continue;
                seen|=b;
                int next=turn[id][z][b];
                if (visited[next]==nodes) continue;
                assert(end<states);
                queue[end]=next;
                visited[next]=nodes;
                parent[end]=first;
                depth[end++]=depth[first]+1;
            }
        }
    }
    std::cerr<<"no witness found ";
    show(d);
    std::exit(1);
}

// Branch on the first orbit of available spoilers met by the extension.
// Keep the other members available in the child. Exclude the whole orbit
// only for later siblings. The witness itself need not be symmetric.
void search(int d, Mask available, Bits group) {
    ++nodes;
    Mask list=witness(d,available);
    while (list.any()) {
        int i=list.first();
        Bits stabilizer=1;
        Mask later=available;
        if (group!=1) {
            for (Bits bits=group; bits; bits&=bits-1) {
                int j=__builtin_ctzll(bits);
                int t=sym[j][i];
                assert(available.has(t));
                if (t==i) stabilizer|=Bits(1)<<j;
                list.clear(t);
                later.clear(t);
            }
        } else {
            list.clear(i);
            later.clear(i);
        }
        Mask next=available;
        next.clear(i);
        for (int u:rows[i]) {
            assert(degree[u]<2);
            if (++degree[u]==2) next=next.minus(uses[u]);
        }
        assert(d<2*n-1);
        chosen[d]=i;
        search(d+1,next,stabilizer);
        for (int u:rows[i]) --degree[u];
        available=later;
    }
}
} // namespace

int main() {
    setup();
    symmetry();
    search(0,initial,(Bits(1)<<sym.size())-1);
    std::cout<<nodes<<" nodes, maximum depth "<<longest<<std::endl;
}
