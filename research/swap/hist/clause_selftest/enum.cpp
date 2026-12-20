// all size-maximum sigma-minimum (3,3,2) partitions of G - v, any v.  Input: n m, then m edges, then K seed.
// Output: "COL" if G itself is (3,3,2)-colourable; else "best smin total" and up to K partitions as strings (0,1,2,u).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adjm[20]; int part[20]; long long total=0; int best=-1, smin=1<<30; bool colourable=false;
vector<string> store; mt19937 rng; int K; long long seen=0;
bool bip(unsigned mask){ int col[20]; memset(col,-1,sizeof col);
  for(int s=0;s<n;s++) if((mask>>s&1)&&col[s]<0){ col[s]=0; int st[20],sp=0; st[sp++]=s;
    while(sp){int a=st[--sp]; unsigned nb=adjm[a]&mask; while(nb){int b=__builtin_ctz(nb); nb&=nb-1; if(col[b]<0){col[b]=1-col[a]; st[sp++]=b;} else if(col[b]==col[a]) return false;}}}
  return true;}
int vs[20],nv; int colr[20];
bool c3rec(int i){ if(i==nv) return true; int v=vs[i]; for(int c=0;c<3;c++){ bool ok=true; for(int j=0;j<i;j++) if((adjm[v]>>vs[j]&1)&&colr[vs[j]]==c){ok=false;break;} if(ok){colr[v]=c; if(c3rec(i+1)) return true;} } return false;}
bool col3(unsigned mask){ nv=0; for(int v=0;v<n;v++) if(mask>>v&1) vs[nv++]=v; return c3rec(0);}
int order_[20]; unsigned pm[3]; int sg=0;
void rec(int i,int nunc){
  if(colourable) return;
  if(i==n){ if(nunc==0){colourable=true;return;}
    int sz=__builtin_popcount(pm[2]);
    if(sz>best||(sz==best&&sg<smin)){best=sz;smin=sg;store.clear();total=0;seen=0;}
    if(sz==best&&sg==smin){ total++; string s(n,'?'); for(int v=0;v<n;v++) s[v]= part[v]==3?'u':char('0'+part[v]);
      seen++; if((int)store.size()<K) store.push_back(s); else { long long r=uniform_int_distribution<long long>(0,seen-1)(rng); if(r<K) store[r]=s; } }
    return; }
  int v=order_[i];
  if(__builtin_popcount(pm[2])+(n-i)<best) return;
  for(int j=2;j>=0;j--){ unsigned nm=pm[j]|(1u<<v); bool ok = j==2? bip(nm): col3(nm); if(!ok) continue;
    int add=__builtin_popcount(adjm[v]&pm[j]); pm[j]=nm; part[v]=j; sg+=add; rec(i+1,nunc); sg-=add; pm[j]&=~(1u<<v); }
  if(nunc==0){ part[v]=3; rec(i+1,1); }
}
int main(){ int m; scanf("%d %d",&n,&m); for(int i=0;i<m;i++){int a,b; scanf("%d %d",&a,&b); adjm[a]|=1u<<b; adjm[b]|=1u<<a;}
  int seed; scanf("%d %d",&K,&seed); rng.seed(seed);
  for(int i=0;i<n;i++) order_[i]=i; sort(order_,order_+n,[](int a,int b){return __builtin_popcount(adjm[a])>__builtin_popcount(adjm[b]);});
  rec(0,0);
  if(colourable){ printf("COL\n"); return 0; }
  if(best<0){ printf("NONE\n"); return 0; }
  printf("%d %d %lld\n",best,smin,total); for(auto&s:store) printf("%s\n",s.c_str()); }
