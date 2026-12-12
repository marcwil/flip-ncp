// longest improving single-flip path, field model, all starts. memoised DFS.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,m; long long Jm[32][32],h[32]; short *memo; int nb[32][32],dg[32];
static inline long long gain(unsigned s,int v){ long long f=h[v]; for(int k=0;k<dg[v];k++){int u=nb[v][k]; f+= ((s>>u)&1)? Jm[v][u] : -Jm[v][u];} return ((s>>v)&1)? -2*f : 2*f; }
static int dfs(unsigned s){ if(memo[s]>=0) return memo[s]; int best=0;
  for(int v=0;v<n;v++) if(gain(s,v)>0){ int r=1+dfs(s^(1u<<v)); if(r>best) best=r; }
  return memo[s]=best; }
int main(){ scanf("%d %d",&n,&m); for(int i=0;i<m;i++){int u,v; long long w; scanf("%d %d %lld",&u,&v,&w); Jm[u][v]+=w; Jm[v][u]+=w;}
  for(int i=0;i<n;i++) scanf("%lld",&h[i]);
  for(int v=0;v<n;v++) for(int u=0;u<n;u++) if(Jm[v][u]) nb[v][dg[v]++]=u;
  memo=malloc(sizeof(short)<<n); memset(memo,-1,sizeof(short)<<n);
  int best=0; unsigned arg=0; for(unsigned s=0;s<(1u<<n);s++){int r=dfs(s); if(r>best){best=r;arg=s;}}
  printf("n=%d longest_any_start=%d argstart=%u from_all_minus=%d\n",n,best,arg,dfs(0)); }
