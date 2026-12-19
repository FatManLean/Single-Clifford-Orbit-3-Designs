/* Orbit labels of label pairs (u,v) in (Z/d)^2 x (Z/d)^2 under SL(2,Z/d) (n = 1).
   Pair index: ((a*d+b)*d+c)*d+e for u=(a,b), v=(c,e).  Writes uint32 labels (0..B-1, numbered by first
   occurrence) to the file given as argv[2].  Generators S=[[0,-1],[1,0]], T=[[1,1],[0,1]] act on (shift,clock). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t *par;
static uint32_t find(uint32_t x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; }
static void unite(uint32_t a,uint32_t b){ a=find(a); b=find(b); if(a!=b){ if(a<b) par[b]=a; else par[a]=b; } }
int main(int argc,char**argv){
  int d=atoi(argv[1]); uint64_t n=(uint64_t)d*d*d*d;
  par=malloc(n*4); for(uint64_t i=0;i<n;i++) par[i]=(uint32_t)i;
  #define ENC(a,b,c,e) ((uint32_t)((((a)*d+(b))*d+(c))*d+(e)))
  for(int a=0;a<d;a++)for(int b=0;b<d;b++)for(int c=0;c<d;c++)for(int e=0;e<d;e++){
    uint32_t x=ENC(a,b,c,e);
    unite(x,ENC((d-b)%d,a,(d-e)%d,c));
    unite(x,ENC((a+b)%d,b,(c+e)%d,e));
  }
  uint32_t *lab=malloc(n*4); uint32_t *map=malloc(n*4); for(uint64_t i=0;i<n;i++) map[i]=0xffffffffu;
  uint32_t B=0;
  for(uint64_t i=0;i<n;i++){ uint32_t r=find((uint32_t)i); if(map[r]==0xffffffffu) map[r]=B++; lab[i]=map[r]; }
  FILE*f=fopen(argv[2],"wb"); fwrite(lab,4,n,f); fclose(f);
  printf("%u\n",B); return 0;
}
