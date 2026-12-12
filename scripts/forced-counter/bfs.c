#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef unsigned long long u64;
int n,v; ll h[40],J[40][40];
int main(int argc,char**argv){FILE*f=fopen(argv[1],"r");fscanf(f,"%d %d",&n,&v);
 for(int i=0;i<n;i++)fscanf(f,"%lld",&h[i]);for(int i=0;i<n;i++)for(int j=0;j<n;j++)fscanf(f,"%lld",&J[i][j]);
 u64 NS=1ULL<<n; unsigned char*seen=calloc(NS/8+1,1); u64 cap=1<<20,top=0;u64*st=malloc(cap*8);
 st[top++]=0;seen[0]|=1; u64 cnt=0; int flag=0; ll phi[40];
 while(top){u64 s=st[--top];cnt++;
  for(int i=0;i<n;i++){ll x=h[i];for(int j=0;j<n;j++)x+=((s>>j)&1)?J[i][j]:-J[i][j];phi[i]=x;}
  for(int i=0;i<n;i++){int si=((s>>i)&1)?1:-1; if(si*phi[i]<0){ if(i==v){flag=1;continue;}
    u64 t=s^(1ULL<<i); if(!(seen[t>>3]&(1<<(t&7)))){seen[t>>3]|=(1<<(t&7)); if(top==cap){cap*=2;st=realloc(st,cap*8);} st[top++]=t;}}}
 }
 printf("%d %llu\n",flag,cnt);return 0;}
