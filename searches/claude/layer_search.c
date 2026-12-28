// As lay.c, plus known limits: extra arguments cap1 cap2 ... = most cells in 1, 2, ... layers (0 = unknown).
// lay2 A B C N percase total caps...: can an AxBxC block hold N cells without a box?
// Layers are AxB (A*B<=25). Largest layer first, up to order of rows and columns; the others in decreasing size, with disjoint rectangle sets.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>
typedef unsigned __int128 W; typedef uint32_t u32;
static int A,B,C,N,R; static W*code; static unsigned char*sz,*rc,*seen; static int best[32],need[12][200][32],cap[16],lo;
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static int perms(int n,int(*out)[6]){int p[6];for(int i=0;i<n;i++)p[i]=i;int c=0;for(;;){memcpy(out[c++],p,sizeof p);int i=n-2;while(i>=0&&p[i]>p[i+1])i--;if(i<0)return c;int j=n-1;while(p[j]<p[i])j--;int q=p[i];p[i]=p[j];p[j]=q;for(int l=i+1,r=n-1;l<r;l++,r--){q=p[l];p[l]=p[r];p[r]=q;}}}
typedef struct{uint64_t nodes;double lim;int to;u32 st[12];}S;
static int rec(S*z,int k,int left,int mx,int room,const u32*L,int n){
 for(int i=0;i<n;i++){u32 m=L[i];int s=sz[m];if(s>mx||s>left)continue;if(s*k<left||s<lo)break;if(rc[m]>room||N-left+s>cap[C-k+1])continue;
  if(k==1){if(s==left){z->st[0]=m;return 1;}continue;}
  if(need[k-1][left-s][s]>room-rc[m])continue;
  if((++z->nodes&255)==0&&now()>z->lim){z->to=1;return 0;}
  z->st[k-1]=m;u32*M=malloc(4ul*(n-i));int q=0,rr=room-rc[m];W c=code[m];
  for(int j=i+1;j<n;j++){u32 x=L[j];if(rc[x]<=rr&&!(code[x]&c))M[q++]=x;}
  int r=rec(z,k-1,left-s,s,rr,M,q);free(M);if(r||z->to)return r;}
 return 0;}
int main(int ac,char**v){A=atoi(v[1]);B=atoi(v[2]);C=atoi(v[3]);N=atoi(v[4]);double per=atof(v[5]),total=atof(v[6]);
 int cells=A*B;for(int j=0;j<16;j++)cap[j]=9999;for(int j=1;j<C&&6+j<ac;j++){cap[j]=atoi(v[6+j]);if(!cap[j])cap[j]=9999;}lo=cap[C-1]<9999?N-cap[C-1]:0;if(lo<0)lo=0;u32 all=1u<<cells;u32 msk[256];R=0;double T=now();
 for(int a=0;a<A;a++)for(int b=a+1;b<A;b++)for(int p=0;p<B;p++)for(int q=p+1;q<B;q++)msk[R++]=1u<<(B*a+p)|1u<<(B*a+q)|1u<<(B*b+p)|1u<<(B*b+q);
 if(R>128||cells>25)return 9;
 code=malloc(16ul*all);sz=malloc(all);rc=malloc(all);seen=calloc(all,1);
 #pragma omp parallel for schedule(static)
 for(u32 m=0;m<all;m++){W k=0;int n=0;for(int i=0;i<R;i++)if((m&msk[i])==msk[i]){k|=(W)1<<i;n++;}code[m]=k;sz[m]=__builtin_popcount(m);rc[m]=n;}
 for(int i=0;i<32;i++)best[i]=200;for(u32 m=0;m<all;m++)if(rc[m]<best[sz[m]])best[sz[m]]=rc[m];
 for(int mx=0;mx<=cells;mx++)for(int l=0;l<200;l++){need[0][l][mx]=l?999:0;for(int k=1;k<=C;k++){int b=999;for(int s=lo;s<=mx&&s<=l;s++){int t=best[s]+need[k-1][l-s][s];if(t<b)b=t;}need[k][l][mx]=b;}}
 static int pa[720][6],pb[720][6];int na=perms(A,pa),nb=perms(B,pb);
 // usable layers by size, largest first
 u32*U=malloc(4ul*all);int nu=0;for(int s=cells;s>=lo;s--){int ok=99999;if(N-s>=0)for(int t=(N+C-1)/C;t<=cells;t++){int l=N-s-t;if(l<0||t<s)continue;int w=best[t]+need[C-2][l][t];if(w<ok)ok=w;}
  if(ok>=999||ok+best[s]>R)continue;for(u32 m=0;m<all;m++)if(sz[m]==s&&rc[m]+ok<=R)U[nu++]=m;}
 u32*reps=malloc(4<<22);int nr=0;for(int s=cells;s*C>=N;s--)for(u32 m=0;m<all;m++){if(sz[m]!=s||s>cap[1]||seen[m]||N-s<0)continue;if(rc[m]+need[C-1][N-s][s]>R)continue;reps[nr++]=m;
  for(int i=0;i<na;i++)for(int j=0;j<nb;j++){u32 x=0;for(u32 y=m;y;y&=y-1){int b=__builtin_ctz(y);x|=1u<<(B*pa[i][b/B]+pb[j][b%B]);}seen[x]=1;}}
 printf("%dx%dx%d N=%d: rectangles %d, first layers %d, usable layers %d, setup %.1fs\n",A,B,C,N,R,nr,nu,now()-T);fflush(stdout);
 int done=0,to=0,found=0,skip=0;uint64_t nodes=0;
 #pragma omp parallel for schedule(dynamic,1)
 for(int i=0;i<nr;i++){if(found||now()-T>total){
   #pragma omp atomic
   skip++;
   continue;}
  u32 m=reps[i];int s=sz[m],n=0;u32*L=malloc(4ul*nu+4);for(int j=0;j<nu;j++){u32 x=U[j];if(sz[x]<=s&&x!=m&&rc[x]+rc[m]<=R&&!(code[x]&code[m]))L[n++]=x;}
  S z={0};z.lim=now()+per;z.st[C-1]=m;int r=rec(&z,C-1,N-s,s,R-rc[m],L,n);free(L);
  #pragma omp critical
  {nodes+=z.nodes;if(r){found++;if(found==1){printf("FOUND:");for(int k=C-1;k>=0;k--)printf(" %u(%d)",z.st[k],sz[z.st[k]]);puts("");}}else if(z.to){to++;if(to<=12)printf("timeout: first layer %u size %d rects %d others %d\n",m,s,rc[m],n);}else done++;fflush(stdout);}}
 printf("RESULT %dx%dx%d N=%d: %s | done %d timeouts %d not started %d of %d, nodes %lu, %.1fs\n",A,B,C,N,found?"POSSIBLE":(to||skip)?"open":"IMPOSSIBLE",done,to,skip,nr,nodes,now()-T);}
