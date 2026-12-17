// Round 2 enumerator: Pi-minimum partitions (|S_t| maximum first, then sigma).
// Usage: enum2 GRAPHFILE T r1 ... rs      (T = index of the 2-part whose size is maximised first)
// Enumerates ALL admissible partitions for EVERY v.  Output:
//   "S n . chi . admissible . sigma_min . maxsize . sigma_pi . count_maxsize . count_sigma_min ."
//   "C size minsigma count"   for every size of S_T that occurs (the size / sigma trade-off)
//   "P v sigma mask_1 .. mask_s" for every partition with |S_T| = maxsize and sigma = sigma_pi
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
int n; vector<u32> adj; vector<unsigned char> chi; vector<unsigned short> ec;
int s, T; vector<int> r; u32 full; int pass_; vector<u32> cur;
long long total; int gbest; int bestBySize[40]; long long cntBySize[40]; long long cntGbest; int M, sp;
void rec(int i, u32 rem, int sig, int v){
    if(i==s-1){
        if(chi[rem]>r[i]) return;
        sig+=ec[rem]; cur[i]=rem; int sz=__builtin_popcount(cur[T]);
        if(pass_==0){ total++; if(sig<gbest){gbest=sig;cntGbest=0;} if(sig==gbest) cntGbest++; cntBySize[sz]++; if(sig<bestBySize[sz]) bestBySize[sz]=sig; }
        else if(sz==M && sig==sp){ printf("P %d %d",v,sig); for(int t=0;t<s;t++) printf(" %u",cur[t]); printf("\n"); }
        return;
    }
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
    fclose(f); full=(1u<<n)-1;
    size_t N=(size_t)1<<n; chi.assign(N,0); ec.assign(N,0);
    for(u32 mask=1;mask<N;mask++){ int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); ec[mask]=ec[rest]+__builtin_popcount(adj[lo]&rest); }
    vector<unsigned char> ind(N,0); ind[0]=1;
    for(u32 mask=1;mask<N;mask++){ int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); ind[mask]= ind[rest] && !(adj[lo]&rest); }
    for(u32 mask=1;mask<N;mask++){
        int lo=__builtin_ctz(mask); u32 rest=mask&(mask-1); u32 cand=rest&~adj[lo]; int b=255; u32 sub=cand;
        while(true){ if(ind[sub]){ int c=1+chi[rest^sub]; if(c<b) b=c; } if(sub==0) break; sub=(sub-1)&cand; }
        chi[mask]=b;
    }
    T=atoi(argv[2]); s=argc-3; r.resize(s); for(int i=0;i<s;i++) r[i]=atoi(argv[3+i]); cur.assign(s,0);
    int sum=0; for(int x:r) sum+=x;
    bool crit=true; for(int v=0;v<n;v++) if(chi[full^(1u<<v)]>=chi[full]) crit=false;
    if(sum!=chi[full]-1 || !crit || r[T]!=2){ printf("BAD\n"); return 2; }
    gbest=INT_MAX; total=0; for(int i=0;i<40;i++){bestBySize[i]=INT_MAX;cntBySize[i]=0;}
    pass_=0; for(int v=0;v<n;v++) rec(0, full^(1u<<v), 0, v);
    M=0; for(int i=0;i<40;i++) if(cntBySize[i]) M=i; sp=bestBySize[M];
    printf("S n %d chi %d admissible %lld sigma_min %d maxsize %d sigma_pi %d count_maxsize %lld count_sigma_min %lld\n",n,(int)chi[full],total,gbest,M,sp,cntBySize[M],cntGbest);
    for(int i=0;i<40;i++) if(cntBySize[i]) printf("C %d %d %lld\n",i,bestBySize[i],cntBySize[i]);
    pass_=1; for(int v=0;v<n;v++) rec(0, full^(1u<<v), 0, v);
    return 0;
}
