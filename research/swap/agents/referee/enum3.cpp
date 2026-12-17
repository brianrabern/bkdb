// Round 4: tests on ALL admissible partitions with |S_T| maximum (any sigma), streamed, constant memory.
// Usage: enum3 GRAPHFILE T DUMP r1 ... rs       (T = index of the 2-part; DUMP = 1 prints every max-size partition)
// Tests (see REPORT4.md for the exact statements):
//   C1      every x outside S_T + v has two neighbours in one component of G[S_T] in different colour classes
//   A / A'  v = y with exactly two neighbours z, z+ in S_T and the component D of v in G[S_T + v] an odd cycle.
//           twin of y: x outside S_T + v with N(x) ^ D = {y, z, z+};  twin of z: N(x) ^ D = {z, y, z-}.
//           U = neighbours in S_T off D.  placement: some part P != T has |N_P(z) - {x_y, x_z}| <= r_P - 1.
// Output: "K key value" lines.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
int n; vector<u32> adj; vector<unsigned char> chi; vector<unsigned short> ec;
int s, T, DUMP; vector<int> r; u32 full; int pass_; vector<u32> cur; int M, sp, gbest;
long long cntBySize[40]; int bestBySize[40];
map<string,long long> K0; int nviol=0; string PFX=""; bool QUIET=false;
struct KK{ long long& operator[](const string&k){ return K0[PFX+k]; } } K;
static inline int pc(u32 x){return __builtin_popcount(x);}
// 2-colour G[mask]; returns false if not bipartite. comps: (side0, side1)
bool twocol(u32 mask, vector<pair<u32,u32>>& comps){
    comps.clear(); u32 rem=mask;
    while(rem){
        int st=__builtin_ctz(rem); u32 s0=1u<<st, s1=0, f0=s0, f1=0; 
        while(f0||f1){
            u32 n1=0; for(u32 f=f0;f;f&=f-1) n1|=adj[__builtin_ctz(f)]; n1&=mask;
            u32 n0=0; for(u32 f=f1;f;f&=f-1) n0|=adj[__builtin_ctz(f)]; n0&=mask;
            f1=n1&~s1; f0=n0&~s0; s1|=n1; s0|=n0;
        }
        if(s0&s1) return false;
        comps.push_back({s0,s1}); rem&=~(s0|s1);
    }
    return true;
}
u32 compOf(int u,u32 mask){ u32 c=1u<<u, f=c; while(f){u32 nb=0; for(u32 g=f;g;g&=g-1) nb|=adj[__builtin_ctz(g)]; f=nb&mask&~c; c|=f;} return c; }
void show(const char*what,int v,int sig,int z,int xy,int xz){
    if(QUIET) return;
    if(nviol++<5){ printf("V %s v=%d sigma=%d z=%d xy=%d xz=%d parts",what,v,sig,z,xy,xz); for(int t=0;t<s;t++) printf(" %u",cur[t]); printf("\n"); }
}
void test(int v,int sig){
    u32 St=cur[T]; int c = (sig>sp); string cs = c? "nonmin":"min";
    K["partitions_maxsize_"+cs]++;
    vector<pair<u32,u32>> comps; twocol(St,comps);
    for(int x=0;x<n;x++){ if(x==v || (St>>x&1)) continue; K["C1_tests_"+cs]++; bool ok=false;
        for(auto&p:comps) if((adj[x]&p.first)&&(adj[x]&p.second)){ok=true;break;}
        if(!ok){ K["C1_viol_"+cs]++; show("C1",v,sig,-1,x,-1);} }
    u32 nbt=adj[v]&St; if(pc(nbt)!=2) return;
    int z1=__builtin_ctz(nbt), z2=31-__builtin_clz(nbt);
    u32 Dp=compOf(z1,St); if(!(Dp>>z2&1)) return; u32 D=Dp|(1u<<v);
    if(pc(D)%2==0) return; for(u32 f=D;f;f&=f-1) if(pc(adj[__builtin_ctz(f)]&D)!=2) return;
    int Lc=pc(D); string Ls = Lc>=9? "9+": to_string(Lc); string tag="_L"+Ls+"_"+cs;
    K["odd_cycle_partitions"+tag]++;
    vector<int> part(n,-1); for(int t=0;t<s;t++) for(u32 f=cur[t];f;f&=f-1) part[__builtin_ctz(f)]=t;
    for(int o=0;o<2;o++){
        int z=o?z2:z1, zp=o?z1:z2; u32 zmm=adj[z]&D&~(1u<<v); int zm=__builtin_ctz(zmm);
        u32 patY=(1u<<v)|(1u<<z)|(1u<<zp), patZ=(1u<<z)|(1u<<v)|(1u<<zm);
        u32 H=St&~(1u<<z)&~(1u<<zp); vector<pair<u32,u32>> hc; twocol(H,hc);
        for(int xy=0;xy<n;xy++){ if(xy==v||(St>>xy&1)||(adj[xy]&D)!=patY) continue; u32 Uy=adj[xy]&St&~D;
            for(int xz=0;xz<n;xz++){ if(xz==v||xz==xy||(St>>xz&1)||(adj[xz]&D)!=patZ) continue; u32 Uz=adj[xz]&St&~D;
                bool place=false; for(int P=0;P<s;P++){ if(P==T) continue; if(pc(adj[z]&cur[P]&~(1u<<xy)&~(1u<<xz))<=r[P]-1){place=true;break;} }
                bool adjc=adj[xy]>>xz&1; int ext=pc(Uy)+pc(Uz);
                string kind = ext==0? "pure" : (ext==1? "one_extra":"two_plus_extras");
                string key=kind+(place?"_applicable":"_silent")+tag;
                K[key]++; if(adjc) K[key+"_adjacent"]++;
                if(place){
                    // ground truth: S3'' = H + v + xy + xz must not be bipartite (size maximum)
                    vector<pair<u32,u32>> tmp; if(twocol(H|(1u<<v)|(1u<<xy)|(1u<<xz),tmp)){ K["groundtruth_viol"]++; show("S3''bipartite",v,sig,z,xy,xz); }
                    if(!adjc){
                        if(ext<=1){ K["LEMMA_viol_"+kind]++; show(ext==0?"LemmaA":"LemmaA'(<=1 extra)",v,sig,z,xy,xz); }
                        else { u32 att=Uy|Uz; if(zm!=zp) att|=1u<<zm; bool ok=false;
                            for(auto&p:hc) if((att&p.first)&&(att&p.second)){ok=true;break;}
                            K["Aprime_criterion_tests"+tag]++; if(!ok){ K["LEMMA_viol_criterion"]++; show("LemmaA'(criterion)",v,sig,z,xy,xz);} }
                    }
                }
            }
        }
    }
}
void rec(int i,u32 rem,int sig,int v){
    if(i==s-1){
        if(chi[rem]>r[i]) return; sig+=ec[rem]; cur[i]=rem; int sz=pc(cur[T]);
        if(pass_==0){ if(sig<gbest) gbest=sig; cntBySize[sz]++; if(sig<bestBySize[sz]) bestBySize[sz]=sig; }
        else if(sz==M){ if(DUMP){ printf("P %d %d",v,sig); for(int t=0;t<s;t++) printf(" %u",cur[t]); printf("\n"); } test(v,sig); }
        else if(sz==M-1){ K["partitions_size_M-1"]++; vector<pair<u32,u32>> comps; twocol(cur[T],comps); bool any=false;
            for(int x=0;x<n&&!any;x++){ if(x==v||(cur[T]>>x&1)) continue; bool ok=false; for(auto&p:comps) if((adj[x]&p.first)&&(adj[x]&p.second)){ok=true;break;} if(!ok) any=true; }
            if(any) K["partitions_size_M-1_with_a_C1_failure"]++;
        }
        if(pass_==1 && sz<M){   // control: Lemma A / A' tests on partitions that are NOT size-maximum
            PFX="CTRL_"; QUIET=true; int keep=sp; sp=INT_MAX; test(v,sig); sp=keep; PFX=""; QUIET=false; }
        return;
    }
    u32 sub=rem;
    while(true){ if(chi[sub]<=r[i]){ cur[i]=sub; rec(i+1,rem^sub,sig+ec[sub],v);} if(sub==0) break; sub=(sub-1)&rem; }
}
int main(int argc,char**argv){
    FILE*f=fopen(argv[1],"r"); int m; if(fscanf(f,"%d %d",&n,&m)!=2) return 1; adj.assign(n,0);
    for(int i=0;i<m;i++){int a,b; if(fscanf(f,"%d %d",&a,&b)!=2) return 1; adj[a]|=1u<<b; adj[b]|=1u<<a;}
    fclose(f); full=(1u<<n)-1; size_t N=(size_t)1<<n; chi.assign(N,0); ec.assign(N,0);
    for(u32 mask=1;mask<N;mask++){ int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); ec[mask]=ec[rest]+pc(adj[lo]&rest); }
    vector<unsigned char> ind(N,0); ind[0]=1;
    for(u32 mask=1;mask<N;mask++){ int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); ind[mask]= ind[rest] && !(adj[lo]&rest); }
    for(u32 mask=1;mask<N;mask++){ int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); u32 cand=rest&~adj[lo]; int b=255; u32 sub=cand;
        while(true){ if(ind[sub]){ int c=1+chi[rest^sub]; if(c<b) b=c; } if(sub==0) break; sub=(sub-1)&cand; } chi[mask]=b; }
    T=atoi(argv[2]); DUMP=atoi(argv[3]); s=argc-4; r.resize(s); for(int i=0;i<s;i++) r[i]=atoi(argv[4+i]); cur.assign(s,0);
    int sum=0; for(int x:r) sum+=x; bool crit=true; for(int v=0;v<n;v++) if(chi[full^(1u<<v)]>=chi[full]) crit=false;
    if(sum!=chi[full]-1 || !crit || r[T]!=2){ printf("BAD\n"); return 2; }
    gbest=INT_MAX; for(int i=0;i<40;i++){bestBySize[i]=INT_MAX;cntBySize[i]=0;}
    pass_=0; for(int v=0;v<n;v++) rec(0,full^(1u<<v),0,v);
    M=0; for(int i=0;i<40;i++) if(cntBySize[i]) M=i; sp=bestBySize[M];
    printf("S n %d chi %d sigma_min %d maxsize %d sigma_pi %d count_maxsize %lld\n",n,(int)chi[full],gbest,M,sp,cntBySize[M]);
    pass_=1; for(int v=0;v<n;v++) rec(0,full^(1u<<v),0,v);
    for(auto&kv:K0) printf("K %s %lld\n",kv.first.c_str(),kv.second);
    return 0;
}
