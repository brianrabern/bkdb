// Complete the coloring on group 0 last, for all its pairings at once.
// Reads one group incidence multiset per line, e.g. 012 013 024 ...
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <random>

using namespace std;
using Pattern = array<int,6>;
using Row = array<int,3>;
constexpr int MaxGroups = 8;
constexpr int MaxColors = 46656; // 6^(8-2)
constexpr int Slots = 3*MaxGroups;
int groups, ncolors;
vector<Pattern> patterns[7];
vector<array<int,Slots>> colors;
int extensions[4096];
uint8_t restriction[MaxColors][Slots][Slots];
int port[MaxGroups][6], degs[MaxGroups];
struct Test { Row g, pos; };
vector<Test> full, openRows;
uint64_t checked = 0, tried = 0;

void generate(int d, int i, int used, Pattern a) {
    if(i==d) {
        if(d!=3 || used==3) patterns[d].push_back(a);
        return;
    }
    for(int v=0;v<3 && v<=used;v++) {
        if(count(a.begin(),a.begin()+i,v)==2) continue;
        a[i]=v;
        generate(d,i+1,max(v+1,used),a);
    }
}

void init() {
    for(int d=3;d<=6;d++) generate(d,0,0,{});
    assert(patterns[3].size()==1 && patterns[4].size()==9 &&
           patterns[5].size()==15 && patterns[6].size()==15);
    vector<Row> perm;
    Row r{0,1,2};
    do { perm.push_back(r); } while(next_permutation(r.begin(),r.end()));
    for(int code=0;code<4096;code++)
        for(int i=0;i<15;i++)
            for(auto p:perm) {
                bool ok=true;
                for(int j=0;j<6;j++)
                    if(p[patterns[6][i][j]]==((code>>(2*j))&3)) ok=false;
                if(ok) extensions[code]|=1<<i;
            }
    for(int a=0;a<ncolors;a++) {
        array<int,Slots> x{};
        int b=a;
        for(int g=1;g<groups;g++) {
            int j=g==1 ? 0 : b%6;
            if(g!=1) b/=6;
            for(int u=0;u<3;u++) x[3*g+u]=perm[j][u];
        }
        colors.push_back(x);
    }
    mt19937 gen(1253);
    shuffle(colors.begin(),colors.end(),gen);
    for(int s=0;s<ncolors;s++)
        for(int i=3;i<3*groups;i++) for(int j=3;j<3*groups;j++) {
            int a=colors[s][i],b=colors[s][j];
            restriction[s][i][j]=a==b ? 3 : 3-a-b;
        }
}

bool verify() {
    int x[6],y[6],a[10],b[10],c[10],n=0;
    for(auto &r:openRows) {
        x[n]=port[r.g[1]][r.pos[1]];
        y[n++]=port[r.g[2]][r.pos[2]];
    }
    n=0;
    for(auto &r:full) {
        a[n]=port[r.g[0]][r.pos[0]];
        b[n]=port[r.g[1]][r.pos[1]];
        c[n++]=port[r.g[2]][r.pos[2]];
    }
    int covered=0;
    for(int s=0;s<ncolors;s++) {
        int i=0;
        for(;i<n;i++) if(restriction[s][a[i]][b[i]]==colors[s][c[i]]) break;
        if(i!=n) continue;
        int code=0;
        for(i=0;i<6;i++) code|=restriction[s][x[i]][y[i]]<<(2*i);
        covered|=extensions[code];
        if(covered==32767) {
            checked+=15; tried+=s+1;
            return true;
        }
    }
    cerr<<"Failure, mask "<<covered<<"\n";
    for(int g=1;g<groups;g++) {
        for(int i=0;i<degs[g];i++) cerr<<port[g][i]%3;
        cerr<<" ";
    }
    return false;
}

bool visit(int g) {
    if(g==groups) return verify();
    for(auto &p:patterns[degs[g]]) {
        for(int i=0;i<degs[g];i++) port[g][i]=3*g+p[i];
        if(!visit(g+1)) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if(argc!=2) return 2;
    groups=stoi(argv[1]);
    if(groups<6 || groups>MaxGroups) return 2;
    ncolors=1;
    for(int i=2;i<groups;i++) ncolors*=6;
    init();
    string line;
    int graphs=0;
    while(getline(cin,line)) {
        istringstream in(line);
        full.clear(); openRows.clear();
        fill(degs,degs+groups,0);
        string row;
        while(in>>row) {
            assert(row.size()==3 && '0'<=row[0] && row[0]<row[1] && row[1]<row[2] && row[2]<'0'+groups);
            Test r{};
            for(int j=0;j<3;j++) {
                int g=r.g[j]=row[j]-'0';
                r.pos[j]=degs[g]++;
            }
            (r.g[0]==0 ? openRows : full).push_back(r);
        }
        assert(openRows.size()==6 && full.size()<=10);
        uint64_t expected=1;
        for(int g=0;g<groups;g++) {
            int d=degs[g];
            assert(d>=3 && d<=6);
            expected*=patterns[d].size();
        }
        auto before=checked;
        if(!visit(1)) { cerr<<line<<"\n";return 1; }
        assert(checked-before==expected);
        graphs++;
    }
    cout<<"Total "<<graphs<<" "<<checked<<" "<<tried<<endl;
}
