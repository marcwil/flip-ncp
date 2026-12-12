// longest improving FLIP path over all starts: memoized DFS on hypercube. reads n m, edges.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,m; long long W[32][32]; int *memo;
static int dfs(unsigned s){
  if(memo[s]>=0) return memo[s];
  int best=0;
  for(int v=0;v<n;v++){ long long g=0; int sv=(s>>v)&1;
    for(int u=0;u<n;u++) if(W[v][u]){ if(((s>>u)&1)==sv) g+=W[v][u]; else g-=W[v][u]; }
    if(g>0){ int r=1+dfs(s^(1u<<v)); if(r>best) best=r; } }
  return memo[s]=best; }
int main(){ scanf("%d %d",&n,&m); for(int i=0;i<m;i++){int u,v; long long w; scanf("%d %d %lld",&u,&v,&w); W[u][v]=W[v][u]=w;}
  memo=malloc(sizeof(int)<<n); memset(memo,-1,sizeof(int)<<n);
  int best=0; unsigned arg=0; for(unsigned s=0;s<(1u<<n);s++){int r=dfs(s); if(r>best){best=r;arg=s;}}
  printf("n=%d longest=%d start=%u from_all_equal=%d\n",n,best,arg,dfs(0)); }
