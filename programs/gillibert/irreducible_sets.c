#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
/* stdin: k nmax naut; nmax out-masks; naut permutations of k colors.
   stdout: canonical irreducible generating masks (min over Aut), one per line, with orbit size. */
static int k, nmax, naut; static uint32_t *outm; static int *aut;
static int gen(uint32_t S){for(int i=0;i<nmax;i++) if(!(S&outm[i])) return 0; return 1;}
static int split(uint32_t S){
  int b[32], m=0; for(int i=0;i<k;i++) if(S>>i&1) b[m++]=i;
  if(m<4) return 0;
  uint32_t first=1u<<b[0];
  for(uint32_t t=0;t<(1u<<(m-1));t++){uint32_t A=first; for(int j=0;j<m-1;j++) if(t>>j&1) A|=1u<<b[j+1];
    uint32_t B=S^A; if(B && gen(A) && gen(B)) return 1;}
  return 0;}
static uint32_t image(uint32_t S,int a){uint32_t r=0; const int *p=aut+a*k; while(S){int i=__builtin_ctz(S); r|=1u<<p[i]; S&=S-1;} return r;}
static uint32_t stack_[1<<24]; static int start_[1<<24];
int main(){
  if(scanf("%d %d %d",&k,&nmax,&naut)!=3) return 1;
  outm=malloc(4*nmax); aut=malloc(sizeof(int)*k*naut);
  for(int i=0;i<nmax;i++){unsigned x; if(scanf("%u",&x)!=1) return 1; outm[i]=x;}
  for(int i=0;i<naut*k;i++) if(scanf("%d",&aut[i])!=1) return 1;
  long total=0; int sp=0; stack_[sp]=0; start_[sp]=0; sp++;
  while(sp){sp--; uint32_t S=stack_[sp]; int st=start_[sp];
    for(int i=st;i<k;i++){uint32_t T=S|1u<<i; if(split(T)) continue;
      stack_[sp]=T; start_[sp]=i+1; sp++;
      if(gen(T)){ total++; int canon=1, stab=0;
        for(int a=0;a<naut;a++){uint32_t I=image(T,a); if(I<T){canon=0;break;} if(I==T) stab++;}
        if(canon) printf("%u %d\n",T,naut/stab);}}}
  fprintf(stderr,"labeled %ld\n",total); return 0;}
