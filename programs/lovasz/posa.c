#include "common.h"
/* usage: ham grpN.txt setsN.txt out.txt [budget]. Output: "W gid idx s1 s2 ... | w1 ... wn" (element ids). */
static int D[16], nd, vis[MAXN], path[MAXN+1], step[MAXN]; static long long nodes, budget;
static unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
static int isnbr0[MAXN];
static int deg(int v){int c=0;for(int j=0;j<nd;j++) if(!vis[T[v][D[j]]]) c++; return c;}
static int cnt[MAXN];
static int adj(int a,int b){for(int j=0;j<nd;j++) if(T[a][D[j]]==b) return 1; return 0;}
static int bad(int v,int w,int len){ /* after moving head v->w */
  if(len==n) return 0;
  if(cnt[0]+isnbr0[w]<1) return 1;
  for(int j=0;j<nd;j++){int x=T[v][D[j]]; if(!vis[x]&&cnt[x]+isnbr0[x]+adj(x,w)<2) return 1;}
  for(int j=0;j<nd;j++){int x=T[w][D[j]]; if(!vis[x]&&cnt[x]+isnbr0[x]+1<2) return 1;}
  return 0;}
static int dfs(int v,int len){
  if(++nodes>budget) return -1;
  if(len==n){ return isnbr0[v]?1:0; }
  int cand[16],key[16],m=0;
  for(int j=0;j<nd;j++){int w=T[v][D[j]]; if(!vis[w]){cand[m]=j; key[m]=cnt[w]*64+(rnd()&63); m++;}}
  for(int a=1;a<m;a++){int c=cand[a],k=key[a],b=a-1; while(b>=0&&key[b]>k){cand[b+1]=cand[b];key[b+1]=key[b];b--;} cand[b+1]=c;key[b+1]=k;}
  for(int a=0;a<m;a++){int w=T[v][D[cand[a]]];
    vis[w]=1; for(int j=0;j<nd;j++) cnt[T[w][D[j]]]--;
    path[len]=w; step[len-1]=D[cand[a]];
    int r= bad(v,w,len+1)?0:dfs(w,len+1);
    if(r) return r;
    vis[w]=0; for(int j=0;j<nd;j++) cnt[T[w][D[j]]]++; }
  return 0;}
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"),*s=fopen(argv[2],"r"),*o=fopen(argv[3],"w");
  long long b0=argc>4?atoll(argv[4]):200000; long long rotlim=argc>5?atoll(argv[5]):10000000; char line[4096]; int tot=0,ok=0,fail=0; long long maxtries=0;
  int curg=-1; while(fgets(line,sizeof line,s)){
    if(line[0]=='G'){ int g; sscanf(line,"G %d",&g); while(curg!=g){ if(!readgroup(f)){fprintf(stderr,"eof\n");return 2;} curg=gid; } continue; }
    if(line[0]!='S') continue;
    int S[8],k=0; char*p=line+1; int x,c; while(sscanf(p,"%d%n",&x,&c)==1){S[k++]=x;p+=c;}
    nd=0; for(int j=0;j<k;j++){D[nd++]=S[j]; if(INV[S[j]]!=S[j]) D[nd++]=INV[S[j]];}
    memset(isnbr0,0,sizeof isnbr0); for(int j=0;j<nd;j++) isnbr0[T[0][INV[D[j]]]]=0; 
    for(int v=0;v<n;v++) isnbr0[v]=1;
    tot++; int found=0; long long tries;
    for(tries=0;tries<2000&&!found;tries++){ memset(vis,0,sizeof vis); vis[0]=1; for(int u=0;u<n;u++) cnt[u]=nd; for(int j=0;j<nd;j++) cnt[T[0][D[j]]]--; path[0]=0; nodes=0; budget=b0;
      int r=dfs(0,1); if(r==1){ found=1; } }
    if(tries>maxtries) maxtries=tries;
    if(found){ found=0; static int pos[MAXN]; long long it;
      for(it=0; it<rotlim; it++){
        int a=path[0], z=path[n-1];
        { int e=-1; for(int j=0;j<nd;j++) if(T[z][D[j]]==a) e=1; if(e>0){found=1;break;} }
        if(rnd()&1){ for(int i=0,j=n-1;i<j;i++,j--){int t=path[i];path[i]=path[j];path[j]=t;} z=path[n-1]; }
        for(int i=0;i<n;i++) pos[path[i]]=i;
        int y=T[z][D[rnd()%nd]], i=pos[y]; if(i>=n-2) continue;
        for(int l=i+1,r=n-1;l<r;l++,r--){int t=path[l];path[l]=path[r];path[r]=t;}
      }
      if(found){ /* rotate so path[0]=start, map to identity by left translation */
        for(int i=0;i<n;i++){ int u=path[i],v=path[(i+1)%n],gg=-1; for(int j=0;j<nd;j++) if(T[u][D[j]]==v) gg=D[j]; step[i]=gg; }
      } else tries=0; }
    if(found){ ok++;
      fprintf(o,"W %d %d",gid,tot); for(int j=0;j<k;j++) fprintf(o," %d",S[j]); fprintf(o," |"); for(int j=0;j<n;j++) fprintf(o," %d",step[j]); fprintf(o,"\n"); }
    else { fail++; fprintf(o,"U %d %d",gid,tot); for(int j=0;j<k;j++) fprintf(o," %d",S[j]); fprintf(o,"\n"); }
  }
  fclose(o); printf("total=%d found=%d unsettled=%d maxtries=%lld\n",tot,ok,fail,maxtries); return 0;}
