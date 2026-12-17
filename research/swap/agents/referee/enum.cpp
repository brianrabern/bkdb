// Referee enumerator (independent of the repo's scripts).
// Usage: enum GRAPHFILE MODE [args]
//   GRAPHFILE: "n m" then m lines "a b"
//   MODE info                       -> prints chi and whether G is vertex-critical
//   MODE crit                       -> prints an induced vertex-critical subgraph with the same chi (n m, edges)
//   MODE parts SLACK r1 r2 ... rs   -> enumerates ALL admissible partitions (every v, every assignment of V-v to
//                                      parts with chi(G[S_i]) <= r_i); prints summary and every partition with
//                                      sigma <= sigma_min + SLACK as "P v sigma mask_1 ... mask_s"
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
int n; vector<u32> adj; vector<unsigned char> chi; vector<unsigned short> ec;
int s; vector<int> r; u32 full;
long long total; int best; int pass; int slack; vector<u32> cur;
void rec(int i, u32 rem, int sig, int v){
    if(i==s-1){
        if(chi[rem]>r[i]) return;
        sig+=ec[rem];
        if(pass==0){ total++; if(sig<best) best=sig; }
        else if(sig<=best+slack){ cur[i]=rem; printf("P %d %d",v,sig); for(int t=0;t<s;t++) printf(" %u",cur[t]); printf("\n"); }
        return;
    }
    // all submasks of rem (including empty)
    u32 sub=rem;
    while(true){
        if(chi[sub]<=r[i]){ cur[i]=sub; rec(i+1, rem^sub, sig+ec[sub], v); }
        if(sub==0) break;
        sub=(sub-1)&rem;
    }
}
int main(int argc,char**argv){
    FILE*f=fopen(argv[1],"r"); int m; if(fscanf(f,"%d %d",&n,&m)!=2) return 1; adj.assign(n,0);
    for(int i=0;i<m;i++){int a,b; if(fscanf(f,"%d %d",&a,&b)!=2) return 1; adj[a]|=1u<<b; adj[b]|=1u<<a;}
    fclose(f); full=(n==32)?~0u:((1u<<n)-1);
    size_t N=(size_t)1<<n; chi.assign(N,0); ec.assign(N,0);
    for(u32 mask=1;mask<N;mask++){
        int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1);
        ec[mask]=ec[rest]+__builtin_popcount(adj[lo]&rest);
    }
    vector<unsigned char> ind(N,0); ind[0]=1;
    for(u32 mask=1;mask<N;mask++){ int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); ind[mask]= ind[rest] && !(adj[lo]&rest); }
    for(u32 mask=1;mask<N;mask++){
        int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); u32 cand=rest&~adj[lo]; int b=255;
        u32 sub=cand;
        while(true){ if(ind[sub]){ int c=1+chi[rest^sub]; if(c<b) b=c; } if(sub==0) break; sub=(sub-1)&cand; }
        chi[mask]=b;
    }
    string mode=argv[2];
    if(mode=="info"){
        bool crit=true; for(int v=0;v<n;v++) if(chi[full^(1u<<v)]>=chi[full]) crit=false;
        int D=0; for(int v=0;v<n;v++) D=max(D,__builtin_popcount(adj[v]));
        printf("n %d m %d chi %d vertex_critical %d maxdeg %d\n",n,(int)ec[full],(int)chi[full],(int)crit,D); return 0;
    }
    if(mode=="crit"){
        u32 mask=full; bool ch=true;
        while(ch){ ch=false; for(int v=0;v<n;v++) if((mask>>v&1) && chi[mask^(1u<<v)]==chi[mask]){ mask^=1u<<v; ch=true; } }
        vector<int> id(n,-1); int k=0; for(int v=0;v<n;v++) if(mask>>v&1) id[v]=k++;
        printf("%d %d\n",k,(int)ec[mask]);
        for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if((mask>>a&1)&&(mask>>b&1)&&(adj[a]>>b&1)) printf("%d %d\n",id[a],id[b]);
        return 0;
    }
    slack=atoi(argv[3]); s=argc-4; r.resize(s); for(int i=0;i<s;i++) r[i]=atoi(argv[4+i]); cur.assign(s,0);
    int sum=0; for(int x:r) sum+=x;
    bool crit=true; for(int v=0;v<n;v++) if(chi[full^(1u<<v)]>=chi[full]) crit=false;
    if(sum!=chi[full]-1 || !crit){ printf("BAD chi %d sum_r %d critical %d\n",(int)chi[full],sum,(int)crit); return 2; }
    best=INT_MAX; total=0;
    for(pass=0;pass<2;pass++){
        for(int v=0;v<n;v++) rec(0, full^(1u<<v), 0, v);
        if(pass==0) printf("S n %d chi %d admissible %lld sigma_min %d\n",n,(int)chi[full],total,best);
    }
    return 0;
}
