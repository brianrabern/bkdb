// One rainbow row on at most five triangles. C++17, assertions on.
// Normalize the initial coloring to identity and the defect to A0 B1 C2.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int n = 5;
constexpr int max_states = 2*2*2*6*6;  // defect readings stay fixed until the last step
constexpr int candidates = 210;       // choose(5,3) * (27 - 6)
using Row = std::array<int,3>;         // port number 3*triangle + initial color
using State = std::array<int,3*n>;
using Bits = std::array<int,n>;
constexpr Row defect{0,4,8};

State identity, capacity;
std::vector<Row> pool, rows;
bool forbidden[candidates]{};
std::uint64_t calls = 0;
int longest = 0;
std::vector<State> path;  // reverse order, excluding the initial coloring

bool rainbow(const State &f, Row r) {
    auto [a,b,c] = r;
    return f[a] != f[b] && f[a] != f[c] && f[b] != f[c];
}

State swapped(State f, int z, int block) {
    for (int p=0; p<3*n; ++p)
        if ((block & (1<<(p/3))) && f[p]!=z) f[p] = 3-z-f[p];
    return f;
}

void show() {
    std::cout << " A0B1C2";
    for (auto r : rows) {
        std::cout << " ";
        for (auto p : r) std::cout << char('A'+p/3) << p%3;
    }
    std::cout << "\n";
}

// Build the three graphs anew at each state. Flip one component per step.
int find_path() {
    State queue[max_states];
    int depth[max_states], parent[max_states];
    depth[0] = 0;
    parent[0] = -1;
    queue[0] = identity;
    int end = 1;
    for (int first=0; first<end; ++first) {
        const State &f = queue[first];
        assert(f[0]==0 && f[4]==1 && f[8]==2);
        Bits cc[3];
        for (auto &c : cc)
            for (int i=0; i<n; ++i) c[i] = 1<<i;
        for (auto r : rows) {
            auto [i,j,k] = r;
            if (f[i]==f[j] && f[i]==f[k]) continue;
            if (f[i]==f[k]) std::swap(j,k);
            else if (f[j]==f[k]) std::swap(i,k);
            assert(f[i]==f[j] && f[k]!=f[i]);
            Bits &c = cc[f[k]];
            int both = c[i/3] | c[j/3];
            for (int &a : c) if (a & both) a = both;
        }
        for (int z=0; z<3; ++z) {
            if (cc[z][(z+1)%3] == cc[z][(z+2)%3]) continue;
            path.clear();
            path.push_back(swapped(f,z,cc[z][(z+1)%3]));
            for (int i=first; i>0; i=parent[i]) path.push_back(queue[i]);
            return depth[first]+1;
        }
        for (int z=0; z<3; ++z) {
            // Restrict to moves preserving the readings of the defect.
            int seen = cc[z][(z+1)%3];
            for (int g=0; g<n; ++g) {
                int block = cc[z][g];
                if (seen & block) continue;
                seen |= block;
                State next = swapped(f,z,block);
                if (std::find(queue,queue+end,next) != queue+end) continue;
                assert(end < max_states);
                depth[end] = depth[first]+1;
                parent[end] = first;
                queue[end++] = next;
            }
        }
    }
    return 0;
}

// A counterexample extending this node must spoil the witness at some
// step. Branch on the first added row that does so, in pool order.
void search() {
    ++calls;
    int d = find_path();
    if (!d) {
        std::cout << "no witness";
        show();
        std::exit(1);
    }
    assert(int(path.size())==d);
    for (int j=0; j<d; ++j) {
        assert(rainbow(path[j],defect)==(j!=0));
        for (auto r : rows) assert(!rainbow(path[j],r));
    }
    if (d > longest) {
        longest = d;
        std::cout << "depth " << d;
        show();
    }
    if (rows.size()==2*n-1) return;
    int list[candidates], len = 0;
    for (int i=0; i<candidates; ++i) {
        if (forbidden[i]) continue;
        auto [a,b,c] = pool[i];
        if (!capacity[a] || !capacity[b] || !capacity[c]) continue;
        for (const auto &f : path)
            if (rainbow(f,pool[i])) {
                list[len++] = i;
                break;
            }
    }
    // Recursive calls overwrite path, so save the entire branch list first.
    for (int j=0; j<len; ++j) {
        int i = list[j];
        forbidden[i] = true;
        auto r = pool[i];
        for (int p : r) --capacity[p];
        rows.push_back(r);
        search();
        rows.pop_back();
        for (int p : r) ++capacity[p];
    }
    for (int j=0; j<len; ++j) forbidden[list[j]] = false;
}
} // namespace

int main() {
    for (int i=0; i<3*n; ++i) {
        identity[i] = i%3;
        capacity[i] = 2;
    }
    for (int p : defect) --capacity[p];
    for (int i=0; i<3*n; ++i)
        for (int j=3*(i/3+1); j<3*n; ++j)
            for (int k=3*(j/3+1); k<3*n; ++k)
                if (!rainbow(identity,{i,j,k})) pool.push_back({i,j,k});
    assert(pool.size()==candidates);
    search();
    std::cout << "calls " << calls << ", maximum depth " << longest << "\n";
}
