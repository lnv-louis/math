// Used in ODD_M.md (m = 11, m = 15). Build: gcc -O2 -o cayley_search cayley_search.c
// Run: ./cayley_search K [maxsol] < table.txt   (table from cayley_tables.g or a hand-built group)
// Search symmetric S (|S|=k, inverse-closed, no identity) in a group with
// all products s*t (s,t in S, t != s^-1) pairwise distinct.
// Input: n then n*n table (0 = identity). Args: k [maxsol]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,k,*T,*inv,*S,ns=0;static unsigned char*used;static long sols=0,maxsol=1,nodes=0;
static int rep[4096],nrep=0;
#define M(a,b) T[(a)*n+(b)]
static int addpair(int g,int*buf,int*nb){int h=inv[g];int cand[2]={g,h};int c=0;
 // products among new elements
 int newp[4096];
 newp[c++]=M(g,g);newp[c++]=M(h,h);
 for(int i=0;i<ns;i++){int s=S[i];for(int j=0;j<2;j++){int x=cand[j];newp[c++]=M(s,x);newp[c++]=M(x,s);}}
 for(int i=0;i<c;i++){int p=newp[i];if(p==0||used[p]){for(int j=0;j<i;j++)used[newp[j]]=0;return 0;}used[p]=1;}
 memcpy(buf,newp,c*sizeof(int));*nb=c;return 1;}
static void rec(int start){nodes++;
 if(ns==k){sols++;printf("SOL");for(int i=0;i<ns;i++)printf(" %d",S[i]);printf(" | missing");for(int p=1;p<n;p++)if(!used[p])printf(" %d",p);printf("\n");fflush(stdout);if(sols>=maxsol)exit(0);return;}
 for(int r=start;r<nrep;r++){int g=rep[r];int buf[4096],nb;if(!addpair(g,buf,&nb))continue;
  S[ns++]=g;S[ns++]=inv[g];rec(r+1);ns-=2;for(int i=0;i<nb;i++)used[buf[i]]=0;}}
int main(int argc,char**argv){k=atoi(argv[1]);if(argc>2)maxsol=atol(argv[2]);int first=-1;if(argc>3)first=atoi(argv[3]);
 if(scanf("%d",&n)!=1)return 1;T=malloc(sizeof(int)*n*n);for(int i=0;i<n*n;i++)scanf("%d",&T[i]);
 inv=malloc(sizeof(int)*n);for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(M(a,b)==0)inv[a]=b;
 used=calloc(n,1);S=malloc(sizeof(int)*(k+2));
 for(int g=1;g<n;g++){if(inv[g]==g){fprintf(stderr,"involution\n");return 1;}if(g<inv[g])rep[nrep++]=g;}
 if(first>=0){ // fix first pair
  int buf[4096],nb;addpair(first,buf,&nb);S[ns++]=first;S[ns++]=inv[first];
  int idx=0;while(rep[idx]!=first&&rep[idx]!=inv[first])idx++;rec(idx+1);}
 else rec(0);
 fprintf(stderr,"done sols=%ld nodes=%ld\n",sols,nodes);return 0;}
