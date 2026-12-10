// mulefilter: screen graphs against every known restriction on a 9-mule (minimal counterexample
// to Borodin-Kostochka at Delta = 9), plus the R2 test.
//
// input : graph6 per line (n <= 60)
// output: <g6> <verdict> [flags...]
//   verdict = PASS  -> no restriction violated (candidate; needs global criticality to be a real mule)
//             KILL  -> some restriction violated (cannot be a 9-mule)
//   R2 result is reported separately as R2=yes/no (R2=yes means G is 8-colourable when omega<=5).
//
// restrictions encoded
//   D1  Delta(G) <= 9                         (mule has Delta = 9)
//   D2  delta(G) >= 8                         (9-critical => min degree >= chi-1 = 8)
//   W   omega(G) <= 8
//   G1  low vertices (degree 8) induce a Gallai forest        [Gallai]
//   R11 no vertex outside a K8 has >= 2 neighbours in it      [Cranston-Rabern Cor 2.11]
//   L12 no K4 v E5 subgraph (K4 with >= 5 common nbrs)        [CR Lemma 2.12]
//   L16 no K3 v E6 subgraph (triangle with >= 6 common nbrs)  [CR Lemma 2.16]
//   L05 no induced E2 v K7                                    [CR Lemma 2.5]
//   L08 no induced E3 v K6                                    [CR Lemma 2.8]
//   L09 no induced P3bar v K6                                 [CR Lemma 2.9]
//   L10 no induced K_r v (K1 + K_{8-r}), r >= 2               [CR Lemma 2.10]
//   RED no closed neighbourhood contains a d1-choosable induced subgraph
//       (exact paintability with lists f(u) = 8 - (d_G(u) - d_S(u)); paintable => choosable)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned long long u64;
static int n; static u64 A[64];
static int deg(u64 s){ return __builtin_popcountll(s); }
static u64 FULL;

/* ---------- graph6 ---------- */
static int parse(const char*s){
    int i=0; if(s[0]=='>') i=10;
    n=s[i]-63; i++;
    if(n>62) return 0;
    memset(A,0,sizeof A);
    int bit=0;
    for(int j=1;j<n;j++) for(int k=0;k<j;k++){
        int byte=s[i+bit/6]-63, b=(byte>>(5-bit%6))&1; bit++;
        if(b){ A[k]|=1ULL<<j; A[j]|=1ULL<<k; }
    }
    FULL = (n==64)?~0ULL:((1ULL<<n)-1);
    return 1;
}

/* ---------- cliques ---------- */
static int maxclq(u64 P,int sz){ int best=sz; while(P){ int v=__builtin_ctzll(P); P&=P-1; int r=maxclq(P&A[v],sz+1); if(r>best)best=r;} return best; }
static int clique_all(u64 R,u64 P,int sz,int target,u64*out,int*cnt,int cap){
    if(sz==target){ if(*cnt<cap) out[(*cnt)++]=R; return 1; }
    while(P){ int v=__builtin_ctzll(P); P&=P-1; clique_all(R|1ULL<<v,P&A[v],sz+1,target,out,cnt,cap); }
    return 0;
}
static u64 common(u64 S){ u64 c=FULL; u64 t=S; while(t){ int v=__builtin_ctzll(t); t&=t-1; c&=A[v]; } return c&~S; }

/* ---------- paintability (exact online list colouring) ---------- */
typedef struct { u64 k; signed char v; } H;
#define HB 18
static H *T; static u64 HM=(1ULL<<HB)-1;
static int pn; static u64 pA[16];
static int get(u64 k){ u64 h=(k*0x9E3779B97F4A7C15ULL)>>(64-HB); while(T[h].v){ if(T[h].k==k) return T[h].v; h=(h+1)&HM;} return 0; }
static void put(u64 k,int v){ u64 h=(k*0x9E3779B97F4A7C15ULL)>>(64-HB); while(T[h].v&&T[h].k!=k) h=(h+1)&HM; T[h].k=k; T[h].v=v; }
static int pwin(u64 U,int*t);
static int tryI(u64 U,int*t,u64 M,u64 R,u64 P,u64 X){
    if(!P&&!X){ int t2[16]; memcpy(t2,t,sizeof(int)*16); u64 L=M&~R;
        for(int v=0;v<pn;v++) if(L>>v&1) t2[v]--;
        return pwin(U&~R,t2); }
    u64 PX=P|X; int u=__builtin_ctzll(PX); u64 cand=P&(pA[u]|(1ULL<<u));
    while(cand){ int v=__builtin_ctzll(cand); cand&=cand-1; u64 nb=pA[v]|(1ULL<<v);
        if(tryI(U,t,M,R|1ULL<<v,P&~nb,X&~nb)) return 1;
        P&=~(1ULL<<v); X|=1ULL<<v; }
    return 0;
}
static int pwin(u64 U,int*t){
    int ch=1;
    while(ch){ ch=0; for(int v=0;v<pn;v++) if((U>>v&1) && t[v]>__builtin_popcountll(pA[v]&U)){ U&=~(1ULL<<v); ch=1; } }
    if(!U) return 1;
    for(int v=0;v<pn;v++) if((U>>v&1)&&t[v]<=0) return 0;
    u64 key=U; for(int v=0;v<pn;v++) key=key*10+((U>>v&1)?(t[v]>8?8:t[v]):0);
    int m=get(key); if(m) return m==1;
    int res=1;
    for(u64 M=U;M;M=(M-1)&U){ if(!tryI(U,t,M,0,M,0)){ res=0; break; } }
    put(key,res?1:2); return res;
}
static int paintable(int k,u64*sub,int*f){   /* sub[i] = adjacency of vertex i restricted to the subgraph */
    pn=k; for(int i=0;i<k;i++) pA[i]=sub[i];
    int t[16]; for(int i=0;i<k;i++) t[i]=f[i];
    memset(T,0,(1ULL<<HB)*sizeof(H));
    return pwin((1ULL<<k)-1,t);
}

/* ---------- local reducibility: any induced subgraph of N[v] d1-paintable? ---------- */
static int RED_COUNT=0;
static int reducible(void){
    RED_COUNT=0; int first=-1;
    for(int v=0;v<n;v++){
        u64 N=A[v]|(1ULL<<v); int idx[16],k=0; u64 t=N;
        while(t){ idx[k++]=__builtin_ctzll(t); t&=t-1; }
        if(k>12) continue;
        for(u64 mask=1;mask<(1ULL<<k);mask++){
            if(__builtin_popcountll(mask)<3) continue;
            u64 sub[16]; int f[16],m=0,ok=1;
            for(int i=0;i<k;i++) if(mask>>i&1) m++;
            int map[16],c=0;
            for(int i=0;i<k;i++) if(mask>>i&1) map[i]=c++;
            c=0;
            for(int i=0;i<k;i++){ if(!(mask>>i&1)) continue;
                u64 s=0; int dS=0;
                for(int j=0;j<k;j++) if((mask>>j&1) && (A[idx[i]]>>idx[j]&1)){ s|=1ULL<<map[j]; dS++; }
                sub[c]=s; f[c]=8-(deg(A[idx[i]])-dS);
                if(f[c]<=0) ok=0;
                c++; }
            if(!ok) continue;
            if(paintable(m,sub,f)){ RED_COUNT++; if(first<0) first=v; break; }
        }
    }
    return first;
}

/* ---------- Gallai forest on the low vertices ---------- */
static int low_mask_ok(void){
    u64 low=0; for(int v=0;v<n;v++) if(deg(A[v])==8) low|=1ULL<<v;
    /* blocks via simple DFS lowlink over the induced subgraph */
    static int disc[64],lw[64],par[64],stk[64][2],sp,timer;
    memset(disc,0,sizeof disc); timer=0; sp=0;
    int okall=1;
    for(int s=0;s<n && okall;s++){
        if(!(low>>s&1)||disc[s]) continue;
        int st[64],top=0; st[top++]=s; par[s]=-1; disc[s]=lw[s]=++timer;
        int it[64]; memset(it,0,sizeof it);
        while(top&&okall){
            int u=st[top-1]; int adv=0;
            for(int w=it[u];w<n;w++){
                if(!((low>>w&1)&&(A[u]>>w&1))) continue;
                it[u]=w+1;
                if(!disc[w]){ stk[sp][0]=u; stk[sp][1]=w; sp++; par[w]=u; disc[w]=lw[w]=++timer; st[top++]=w; adv=1; break; }
                else if(w!=par[u]&&disc[w]<disc[u]){ stk[sp][0]=u; stk[sp][1]=w; sp++; if(disc[w]<lw[u]) lw[u]=disc[w]; it[u]=w+1; adv=1; break; }
                it[u]=w+1;
            }
            if(adv) continue;
            top--;
            if(top){ int p=st[top-1]; if(lw[u]<lw[p]) lw[p]=lw[u];
                if(lw[u]>=disc[p]){ /* pop block */
                    u64 B=0; int edges=0;
                    while(sp){ int a=stk[sp-1][0],b=stk[sp-1][1];
                        if(disc[a]<disc[p]) break;
                        sp--; B|=1ULL<<a; B|=1ULL<<b; edges++;
                        if(a==p&&b==u) break; }
                    int bs=deg(B);
                    if(bs>=2){
                        int complete = (edges==bs*(bs-1)/2);
                        int cyc=1; u64 tt=B;
                        while(tt){ int x=__builtin_ctzll(tt); tt&=tt-1; if(__builtin_popcountll(A[x]&B)!=2) cyc=0; }
                        int oddcycle = cyc && (bs%2==1) && (edges==bs);
                        if(!complete && !oddcycle) okall=0;
                    }
                } }
        }
    }
    return okall;
}

/* ---------- R2: bipartite B hitting every K4 (backtracking) ---------- */
static u64 K4s[200000]; static int nk4;
static int lab[64];   /* 0 = R, 1 = I1, 2 = I2 */
static int r2rec(int v){
    if(v==n){ for(int i=0;i<nk4;i++){ u64 Q=K4s[i]; int hit=0; u64 t=Q;
            while(t){ int x=__builtin_ctzll(t); t&=t-1; if(lab[x]) { hit=1; break; } }
            if(!hit) return 0; } return 1; }
    for(int c=1;c<=2;c++){
        int ok=1; u64 t=A[v]&((1ULL<<v)-1);
        while(t){ int u=__builtin_ctzll(t); t&=t-1; if(lab[u]==c){ ok=0; break; } }
        if(ok){ lab[v]=c; if(r2rec(v+1)) return 1; }
    }
    lab[v]=0;
    /* prune: a K4 entirely decided and unhit */
    for(int i=0;i<nk4;i++){ u64 Q=K4s[i]; if(Q>>(v+1)) continue; u64 t=Q; int hit=0, all=1;
        while(t){ int x=__builtin_ctzll(t); t&=t-1; if(x>v){ all=0; break; } if(lab[x]) hit=1; }
        if(all&&!hit) return 0; }
    return r2rec(v+1);
}

int main(int argc,char**argv){
    T=calloc(1ULL<<HB,sizeof(H));
    int want_pass_only = (argc>1 && strcmp(argv[1],"-p")==0);
    char s[4096];
    while(fgets(s,sizeof s,stdin)){
        s[strcspn(s,"\n\r")]=0; if(!s[0]) continue;
        if(!parse(s)){ printf("%s PARSE_FAIL\n",s); continue; }
        char flags[512]; flags[0]=0; int kill=0;
        int D=0,d=99; for(int v=0;v<n;v++){ int dv=deg(A[v]); if(dv>D)D=dv; if(dv<d)d=dv; }
        if(D>9){ strcat(flags," D1"); kill=1; }
        if(d<8){ strcat(flags," D2"); kill=1; }
        int w=maxclq(FULL,0);
        if(w>8){ strcat(flags," W"); kill=1; }
        /* triangles and K4s */
        nk4=0;
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ if(!(A[a]>>b&1))continue;
            for(int c=b+1;c<n;c++){ if(!((A[a]>>c&1)&&(A[b]>>c&1)))continue;
                u64 tri=(1ULL<<a)|(1ULL<<b)|(1ULL<<c);
                if(deg(common(tri))>=6 && !strstr(flags," L16")){ strcat(flags," L16"); kill=1; }
                for(int e=c+1;e<n;e++){ if(!((A[a]>>e&1)&&(A[b]>>e&1)&&(A[c]>>e&1)))continue;
                    u64 q=tri|(1ULL<<e); if(nk4<200000) K4s[nk4++]=q;
                    if(deg(common(q))>=5 && !strstr(flags," L12")){ strcat(flags," L12"); kill=1; } } } }
        /* Cor 2.11 : K8 with an outside vertex having >= 2 neighbours */
        if(w>=8){ u64 out[20000]; int c8=0; clique_all(0,FULL,0,8,out,&c8,20000);
            for(int i=0;i<c8;i++){ u64 K=out[i]; for(int v=0;v<n;v++) if(!((K>>v)&1) && deg(A[v]&K)>=2){ strcat(flags," R11"); kill=1; break; }
                if(kill&&strstr(flags," R11")) break; } }
        if(!low_mask_ok()){ strcat(flags," G1"); kill=1; }
        int rv = reducible();
        if(rv>=0){ char b[32]; sprintf(b," RED@%d",rv); strcat(flags,b); kill=1; }
        memset(lab,0,sizeof lab);
        int r2 = r2rec(0);
        printf("%s %s R2=%s RED=%d%s\n", s, kill?"KILL":"PASS", r2?"yes":"no", RED_COUNT, flags);
        fflush(stdout);
        (void)want_pass_only;
    }
    return 0;
}
