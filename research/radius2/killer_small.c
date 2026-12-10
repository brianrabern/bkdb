
// killer: first Alon-Tarsi d1-reducible induced configuration spanning 2 or 3 blocks (size <= 11),
// densest candidates first.  Input: graph6 lines (blocks = 5 consecutive vertices).  Arg1 = time limit (s).
// Output per graph: "HIT v1 v2 ..." | "NONE" (exhaustive) | "TIMEOUT"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef struct {uint64_t k; int64_t c;} E;
static E *T; static size_t TC; static uint64_t *K1,*K2; static int64_t *C1,*C2;
static size_t hsh(uint64_t k,size_t M){k^=k>>33;k*=0xff51afd7ed558ccdULL;k^=k>>33;return k&(M-1);}
#define MAXM (1u<<25)
int at(int n,int adj[12][12],int *low){
  int d[12]={0},m=0,cap[12];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(adj[i][j])d[i]++;
  for(int i=0;i<n;i++){cap[i]=d[i]-2+(low?low[i]:0);if(cap[i]<0)return 0;m+=d[i];}
  m/=2; int sc=0;for(int i=0;i<n;i++)sc+=cap[i]; if(m>sc)return 0;
  int eu[80],ev[80],ne=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j]){eu[ne]=i;ev[ne]=j;ne++;}
  size_t na=1; K1[0]=0;C1[0]=1;
  for(int e=0;e<ne;e++){
    int u=eu[e],v=ev[e];
    size_t M=16; while(M<4*na) M<<=1; if(M>TC){fprintf(stderr,"overflow\n");exit(1);}
    for(size_t h=0;h<M;h++)T[h].k=~0ULL;
    size_t nb=0;
    for(size_t a=0;a<na;a++){uint64_t k=K1[a];int64_t c=C1[a];
      for(int s=0;s<2;s++){int x=s?v:u; if((int)((k>>(4*x))&15)>=cap[x])continue;
        uint64_t k2=k+(1ULL<<(4*x)); int64_t c2=s?-c:c; size_t h=hsh(k2,M);
        while(T[h].k!=~0ULL&&T[h].k!=k2)h=(h+1)&(M-1);
        if(T[h].k==~0ULL){T[h].k=k2;T[h].c=c2;}else T[h].c+=c2;}}
    for(size_t h=0;h<M;h++)if(T[h].k!=~0ULL&&T[h].c!=0){K2[nb]=T[h].k;C2[nb]=T[h].c;nb++;}
    uint64_t*tk=K1;K1=K2;K2=tk;int64_t*tc=C1;C1=C2;C2=tc;na=nb;
    if(na==0)return 0; if(na>MAXM){fprintf(stderr,"toomany\n");exit(1);}
  }
  return na>0;
}

typedef struct { double dens; int nb; int bl[3]; unsigned mask; int sz; } Cand;
static int cmpc(const void*a,const void*b){ const Cand*x=a,*y=b; if(x->sz!=y->sz) return x->sz-y->sz; if(x->dens>y->dens) return -1; if(x->dens<y->dens) return 1; return 0; }
int main(int argc,char**argv){
  double TL=argc>1?atof(argv[1]):60;
  TC=1ull<<27;T=malloc(TC*sizeof(E));K1=malloc(2ull*MAXM*8);K2=malloc(2ull*MAXM*8);C1=malloc(2ull*MAXM*8);C2=malloc(2ull*MAXM*8);
  static char s[100000];
  Cand *cs=malloc(sizeof(Cand)*4000000);
  while(fgets(s,sizeof s,stdin)){
    s[strcspn(s,"\r\n")]=0; if(!s[0]) continue;
    int n=s[0]-63; static unsigned char A[64][64]; memset(A,0,sizeof A);
    int bit=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=((s[1+bit/6]-63)>>(5-bit%6))&1; bit++; if(b) A[i][j]=A[j][i]=1; }
    int m=n/5; long nc=0; clock_t t0=clock();
    for(int t=2;t<=3;t++){
      int bl[3];
      for(bl[0]=0;bl[0]<m;bl[0]++) for(bl[1]=bl[0]+1;bl[1]<m;bl[1]++) for(bl[2]=(t==3?bl[1]+1:0);bl[2]<(t==3?m:1);bl[2]++){
        int V[15],k=0; for(int q=0;q<t;q++) for(int a=0;a<5;a++) V[k++]=5*bl[q]+a;
        unsigned adj[15]; for(int i=0;i<k;i++){ adj[i]=0; for(int j=0;j<k;j++) if(i!=j&&A[V[i]][V[j]]) adj[i]|=1u<<j; }
        unsigned bm[3]; for(int q=0;q<t;q++) bm[q]=0x1Fu<<(5*q);
        for(unsigned mask=1;mask<(1u<<k);mask++){
          int ok=1; for(int q=0;q<t;q++) if(!(mask&bm[q])){ok=0;break;} if(!ok) continue;
          int sz=__builtin_popcount(mask); if(sz>11) continue;
          int e2=0,dmin=99; for(int i=0;i<k;i++) if(mask>>i&1){ int d=__builtin_popcount(adj[i]&mask); e2+=d; if(d<dmin) dmin=d; }
          if(dmin<2 || e2/2<2*sz) continue;
          unsigned comp=mask&-mask, fr=comp; while(fr){ int i=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[i]&mask&~comp; comp|=nw; fr|=nw; }
          if(comp!=mask) continue;
          Cand c; c.dens=(double)(e2/2)/sz; c.nb=t; c.bl[0]=bl[0]; c.bl[1]=bl[1]; c.bl[2]=(t==3?bl[2]:-1); c.mask=mask; c.sz=sz; cs[nc++]=c;
        }
      }
    }
    qsort(cs,nc,sizeof(Cand),cmpc);
    int found=0, timed=0;
    for(long ci=0;ci<nc;ci++){
      if((double)(clock()-t0)/CLOCKS_PER_SEC>TL){ timed=1; break; }
      Cand*c=&cs[ci]; int V[15],k=0; for(int q=0;q<c->nb;q++) for(int a=0;a<5;a++) V[k++]=5*c->bl[q]+a;
      int S[12],z=0; for(int i=0;i<k;i++) if(c->mask>>i&1) S[z++]=V[i];
      int adj[12][12]; for(int i=0;i<z;i++) for(int j=0;j<z;j++) adj[i][j]=(i!=j&&A[S[i]][S[j]]);
      if(at(z,adj,0)){
        // greedy minimisation: drop vertices while the induced configuration stays AT-reducible
        int changed=1;
        while(changed){ changed=0;
          for(int del=0;del<z;del++){
            int T2[12],z2=0; for(int i=0;i<z;i++) if(i!=del) T2[z2++]=S[i];
            int a2[12][12],e=0,dmin=99; for(int i=0;i<z2;i++){int d=0; for(int j=0;j<z2;j++){a2[i][j]=(i!=j&&A[T2[i]][T2[j]]); d+=a2[i][j];} e+=d; if(d<dmin)dmin=d;}
            if(dmin<2||e/2<2*z2) continue;
            if(at(z2,a2,0)){ for(int i=0;i<z2;i++) S[i]=T2[i]; z=z2; changed=1; break; }
          }
        }
        printf("HIT"); for(int i=0;i<z;i++) printf(" %d",S[i]); printf("\n"); fflush(stdout); found=1; break; }
    }
    if(!found) { printf(timed?"TIMEOUT\n":"NONE\n"); fflush(stdout); }
  }
}
