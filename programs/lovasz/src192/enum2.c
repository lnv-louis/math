#include "common.h"
#include <time.h>
/* Aut-orbit reps of irredundant generating sets of inverse-classes, by brute force plus orbit hashing.
   usage: enum2 rest.txt job njobs out.txt aut_files... -- grp_files...
   Groups: ids in rest.txt whose position mod njobs == job. Checks each Aut generator is an automorphism.
   Every irredundant generating set is enumerated once; a set not yet hashed starts a new orbit (BFS under Aut).
   Check: sum of orbit sizes == brute count, per size. */
#define MAXG 64
static int nag, AG[MAXG][MAXN], ACL[MAXG][MAXN];
static int X[10]; static long long brute[10], orbsum[10], nrep[10];
static uint64_t *H; static uint64_t hcap, hcnt;
static uint64_t *Q; static uint64_t qcap;
static FILE *out; static int bad;
static uint64_t mix(uint64_t x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static uint64_t keyof(const int*c,int k){ int a[10]; memcpy(a,c,k*sizeof(int));
  for(int i=1;i<k;i++){int v=a[i],j=i-1; while(j>=0&&a[j]>v){a[j+1]=a[j];j--;} a[j+1]=v;}
  uint64_t key=k; for(int i=0;i<k;i++) key=(key<<8)|(uint64_t)(a[i]+1); return key;}
static void hgrow(void);
static int hins(uint64_t key){ /* 1 if new */
  uint64_t h=mix(key)&(hcap-1); while(H[h]){ if(H[h]==key) return 0; h=(h+1)&(hcap-1);} H[h]=key; hcnt++;
  if(hcnt*10>hcap*7) hgrow(); return 1;}
static int hhas(uint64_t key){ uint64_t h=mix(key)&(hcap-1); while(H[h]){ if(H[h]==key) return 1; h=(h+1)&(hcap-1);} return 0;}
static void hgrow(void){ uint64_t oc=hcap,*O=H; hcap*=2; H=calloc(hcap,8); if(!H){fprintf(stderr,"oom\n");exit(3);} hcnt=0;
  for(uint64_t i=0;i<oc;i++) if(O[i]){ uint64_t h=mix(O[i])&(hcap-1); while(H[h]) h=(h+1)&(hcap-1); H[h]=O[i]; hcnt++; } free(O);}
static int hit(const int*g,int k,int target){ bs b; memset(&b,0,sizeof b); int q[MAXN],h=0,t=0; q[t++]=0; bset(&b,0);
  while(h<t){int x=q[h++]; for(int j=0;j<k;j++){int y=T[x][g[j]]; if(!bget(&b,y)){ if(y==target) return 1; bset(&b,y);q[t++]=y;}}} return 0;}
static void neworbit(int k){ /* X[0..k-1] element ids */
  int c[10]; for(int i=0;i<k;i++) c[i]=CLS[X[i]];
  uint64_t key=keyof(c,k); hins(key); uint64_t qh=0,qt=0; Q[qt++]=key; long long sz=1;
  while(qh<qt){ uint64_t kk=Q[qh++]; int el[10]; for(int i=k-1;i>=0;i--){ el[i]=(int)(kk&255)-1; kk>>=8; }
    for(int a=0;a<nag;a++){ int im[10]; for(int i=0;i<k;i++) im[i]=ACL[a][el[i]]; uint64_t k2=keyof(im,k);
      if(hins(k2)){ if(qt==qcap){ qcap*=2; Q=realloc(Q,qcap*8); if(!Q){fprintf(stderr,"oom q\n");exit(3);} } Q[qt++]=k2; sz++; } } }
  orbsum[k]+=sz; nrep[k]++;
  fprintf(out,"S"); for(int i=0;i<k;i++) fprintf(out," %d",X[i]); fprintf(out,"\n");}
static void dfs(int start,int k){ bs Hs=gen(X,k);
  for(int ci=start;ci<ncls;ci++){ int c=CREP[ci]; if(bget(&Hs,c)) continue;
    int ok=1,tmp[10];
    for(int i=0;i<k&&ok;i++){int m=0; for(int j=0;j<k;j++) if(j!=i) tmp[m++]=X[j]; tmp[m++]=c; if(hit(tmp,m,X[i])) ok=0;}
    if(!ok) continue; X[k]=c; bs F=gen(X,k+1);
    if(bcount(&F)==n){ brute[k+1]++; int cc[10]; for(int i=0;i<=k;i++) cc[i]=CLS[X[i]]; if(!hhas(keyof(cc,k+1))) neworbit(k+1); }
    else if(k+1<9) dfs(ci+1,k+1); } }
/* aut store */
static int nA, Aid[2000], Ang[2000]; static long long Asz[2000]; static int *Adata[2000];
static void loadaut(const char*fn){ FILE*f=fopen(fn,"r"); if(!f){fprintf(stderr,"no %s\n",fn);exit(2);} int id,ng; long long sz;
  while(fscanf(f," A %d %lld %d",&id,&sz,&ng)==3){ Aid[nA]=id; Asz[nA]=sz; Ang[nA]=ng; Adata[nA]=malloc(sizeof(int)*ng*192);
    for(int i=0;i<ng*192;i++) if(fscanf(f,"%d",&Adata[nA][i])!=1) exit(2); nA++; } fclose(f);}
int main(int argc,char**argv){ int rest[2000],nr=0; FILE*fr=fopen(argv[1],"r"); while(fscanf(fr,"%d",&rest[nr])==1) nr++;
  int job=atoi(argv[2]),nj=atoi(argv[3]); out=fopen(argv[4],"w"); int a=5; for(;a<argc&&strcmp(argv[a],"--");a++) loadaut(argv[a]); a++;
  hcap=1<<20; H=calloc(hcap,8); qcap=1<<20; Q=malloc(qcap*8);
  for(;a<argc;a++){ FILE*f=fopen(argv[a],"r");
    while(readgroup(f)){ int pos=-1; for(int i=0;i<nr;i++) if(rest[i]==gid) pos=i; if(pos<0||pos%nj!=job) continue;
      int ai=-1; for(int i=0;i<nA;i++) if(Aid[i]==gid) ai=i; if(ai<0){ fprintf(out,"MISSINGAUT %d\n",gid); bad++; continue; }
      if(Asz[ai]!=autsz){ fprintf(out,"AUTSIZE %d\n",gid); bad++; }
      nag=Ang[ai]; if(nag>MAXG){fprintf(stderr,"maxg\n");exit(2);}
      for(int g=0;g<nag;g++){ int seen[MAXN]={0}; for(int x=0;x<n;x++){ AG[g][x]=Adata[ai][g*192+x]; seen[AG[g][x]]++; }
        for(int x=0;x<n;x++) if(seen[x]!=1){ fprintf(out,"NOTBIJ %d\n",gid); bad++; }
        for(int x=0;x<n;x++) for(int y=0;y<n;y++) if(AG[g][T[x][y]]!=T[AG[g][x]][AG[g][y]]){ fprintf(out,"NOTHOM %d\n",gid); bad++; x=n; break; }
        for(int c=0;c<ncls;c++) ACL[g][c]=CLS[AG[g][CREP[c]]]; }
      clock_t t0=clock(); memset(brute,0,sizeof brute); memset(orbsum,0,sizeof orbsum); memset(nrep,0,sizeof nrep);
      memset(H,0,hcap*8); hcnt=0;
      fprintf(out,"G %d\n",gid);
      dfs(0,0);
      int ok=1; long long tb=0,tr=0; for(int k=1;k<10;k++){ if(brute[k]!=orbsum[k]) ok=0; tb+=brute[k]; tr+=nrep[k]; }
      if(!ok) bad++;
      printf("R %d aut=%lld sets=%lld brute=%lld check=%s ms=%.0f",gid,autsz,tr,tb,ok?"OK":"BAD",1000.0*(clock()-t0)/CLOCKS_PER_SEC);
      for(int k=1;k<10;k++) if(brute[k]) printf(" k%d=%lld/%lld",k,nrep[k],brute[k]); printf("\n"); fflush(stdout);
      fflush(out); }
    fclose(f); }
  printf("END bad=%d\n",bad); fclose(out); return bad?1:0; }
