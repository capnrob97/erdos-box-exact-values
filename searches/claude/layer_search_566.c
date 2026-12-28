// chk A B C N seconds_per_class from step caps...   Can an AxBxC block hold exactly N cells without a box?
// Written by Claude (27 Dec 2026), separately from solver11. Based on Claude's lay2.c of 25 Dec 2026.
// Layers are AxB (A*B<=30) bit masks. Two layers are compatible if no rectangle is filled in both, i.e. for every pair
// of rows the columns filled in both rows AND in both layers are at most one. For this each layer has one 64-bit word
// P with one field of B bits for each pair of rows. No list of rectangles is stored.
// The layers are ordered by class (up to row and column permutations; classes sorted by size, largest first):
// the first layer is the representative of the smallest class number; no other layer has a smaller class number.
// caps = most cells in 1, 2, ..., C-1 layers. Prints one line per class; classes from, from+step, ...
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef unsigned char u8;
typedef struct{u64 p;u32 m;u8 s,r;u16 c;}I;
static int A,B,C,N,R,best[40],need[14][230][40],cap[20],lo; static u64 ONE; static double T0;
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static inline int clash(u64 a,u64 b){u64 t=a&b,z=t;for(int i=1;i<B;i++)z|=t>>i;z&=ONE;return (t&(t-z))!=0;}
static u64 word(u32 m){u64 p=0;int k=0;u32 f=(1u<<B)-1;for(int a=0;a<A;a++)for(int b=a+1;b<A;b++)p|=(u64)((m>>(B*a))&(m>>(B*b))&f)<<(B*k++);return p;}
static int rects(u64 p){int n=0;for(u32 f=(1u<<B)-1;p;p>>=B){int c=__builtin_popcount(p&f);n+=c*(c-1)/2;}return n;}
static int perms(int n,int(*o)[6]){int c=0,p[6]={0,1,2,3,4,5};for(;;){memcpy(o[c++],p,sizeof p);int i=n-2;while(i>=0&&p[i]>p[i+1])i--;if(i<0)return c;int j=n-1;while(p[j]<p[i])j--;int q=p[i];p[i]=p[j];p[j]=q;for(int l=i+1,r=n-1;l<r;l++,r--){q=p[l];p[l]=p[r];p[r]=q;}}}
typedef struct{u64 nodes;double lim;int to;u32 st[14];I*buf[14];size_t cp[14];}S;
// first position in the list (sorted by size, largest first) with size <= s
static size_t pos(const I*L,size_t n,int s){size_t a=0,b=n;while(a<b){size_t m=(a+b)/2;if(L[m].s<=s)b=m;else a=m+1;}return a;}
static int smallest(int k,int left,int mx){int s=left-(k-1)*mx;return s<lo?lo:s;}
// k layers with `left` cells in all, sizes <= mx, at most `room` rectangles, all from L (compatible with everything chosen)
static int rec(S*z,int k,int left,int mx,int room,const I*L,size_t n){
 for(size_t i=pos(L,n,mx<left?mx:left);i<n;i++){int s=L[i].s;if(s*k<left||s<lo)break;
  if(L[i].r>room||N-left+s>cap[C-k+1])continue;
  if(k==1){if(s==left){z->st[0]=L[i].m;return 1;}continue;}
  if(need[k-1][left-s][s]>room-L[i].r)continue;
  if((++z->nodes&63)==0&&now()>z->lim){z->to=1;return 0;}
  z->st[k-1]=L[i].m;u64 c=L[i].p;int rr=room-L[i].r,l2=left-s;
  if(k==2){for(size_t j=pos(L,n,l2);j<n&&L[j].s==l2;j++)if(j>=i&&L[j].r<=rr&&!clash(L[j].p,c)){z->st[0]=L[j].m;return 1;}continue;}
  size_t e=pos(L,n,smallest(k-1,l2,s)-1);if(e<=i)continue;
  if(z->cp[k]<e-i){free(z->buf[k]);z->cp[k]=e-i;z->buf[k]=malloc(sizeof(I)*(e-i));if(!z->buf[k]){puts("no memory");exit(3);}}
  I*M=z->buf[k];size_t q=0;for(size_t j=i;j<e;j++)if(L[j].r<=rr&&!clash(L[j].p,c))M[q++]=L[j];
  if(rec(z,k-1,l2,s,rr,M,q))return 1;if(z->to)return 0;}
 return 0;}
int main(int ac,char**v){setvbuf(stdout,0,_IOLBF,0);if(ac<8)return 9;A=atoi(v[1]);B=atoi(v[2]);C=atoi(v[3]);N=atoi(v[4]);double per=atof(v[5]);int from=atoi(v[6]),step=atoi(v[7]);
 int cells=A*B,F=A*(A-1)/2;R=F*(B*(B-1)/2);if(cells>30||F*B>63||A>6||B>6||C>12)return 9;
 for(int j=0;j<20;j++)cap[j]=9999;for(int j=1;j<C&&7+j<ac;j++)if(atoi(v[7+j]))cap[j]=atoi(v[7+j]);
 lo=cap[C-1]<9999?N-cap[C-1]:0;if(lo<0)lo=0;ONE=0;for(int k=0;k<F;k++)ONE|=1ull<<(B*k);T0=now();u32 all=1u<<cells;
 for(int i=0;i<40;i++)best[i]=999;
 #pragma omp parallel
 {int b[40];for(int i=0;i<40;i++)b[i]=999;
  #pragma omp for schedule(static)
  for(u32 m=0;m<all;m++){int s=__builtin_popcount(m);if(s<lo)continue;int r=rects(word(m));if(r<b[s])b[s]=r;}
  #pragma omp critical
  for(int i=0;i<40;i++)if(b[i]<best[i])best[i]=b[i];}
 for(int mx=0;mx<=cells;mx++)for(int l=0;l<230;l++){need[0][l][mx]=l?999:0;for(int k=1;k<=C;k++){int b=999;for(int s=lo;s<=mx&&s<=l;s++){int t=best[s]+need[k-1][l-s][s];if(t<b)b=t;}need[k][l][mx]=b;}}
 // most rectangles a layer of size s may have: the other C-1 layers need at least this many (any sizes)
 int lim[40];for(int s=0;s<=cells;s++){lim[s]=-1;if(s>=lo&&N>=s&&need[C-1][N-s][cells]<999)lim[s]=R-need[C-1][N-s][cells];}
 if(cap[1]<9999)for(int s=cap[1]+1;s<=cells;s++)lim[s]=-1;
 size_t cnt[40]={0},off[40],nu=0;
 #pragma omp parallel for schedule(static) reduction(+:cnt[:40])
 for(u32 m=0;m<all;m++){int s=__builtin_popcount(m);if(lim[s]>=0&&rects(word(m))<=lim[s])cnt[s]++;}
 for(int s=cells;s>=0;s--){off[s]=nu;nu+=cnt[s];}
 I*U=malloc(sizeof(I)*(nu+1));if(!U)return 3;size_t w[40];memcpy(w,off,sizeof w);
 {int nt=omp_get_max_threads();size_t(*c)[40]=calloc(nt+1,sizeof*c);
  #pragma omp parallel num_threads(nt)
  {int t=omp_get_thread_num();u32 a=(u32)((u64)all*t/nt),b=(u32)((u64)all*(t+1)/nt);
   for(u32 m=a;m<b;m++){int s=__builtin_popcount(m);if(lim[s]>=0&&rects(word(m))<=lim[s])c[t+1][s]++;}
   #pragma omp barrier
   #pragma omp single
   for(int i=1;i<=nt;i++)for(int s=0;s<40;s++)c[i][s]+=c[i-1][s];
   size_t p[40];for(int s=0;s<40;s++)p[s]=w[s]+c[t][s];
   for(u32 m=a;m<b;m++){int s=__builtin_popcount(m);if(lim[s]<0)continue;u64 q=word(m);int r=rects(q);if(r<=lim[s])U[p[s]++]=(I){q,m,s,r,65535};}}}
 // classes of layers that can be the largest one (size*C >= N)
 static int pa[720][6],pb[720][6];int na=perms(A,pa),nb=perms(B,pb);u16*cl=malloc(2ul*all);if(!cl)return 3;memset(cl,255,2ul*all);
 u32*rep=malloc(4*65536);int nr=0;size_t orb=0;static u32 row[720][64];for(int j=0;j<nb;j++)for(u32 x=0;x<(1u<<B);x++){u32 y=0;for(int b=0;b<B;b++)if(x>>b&1)y|=1u<<pb[j][b];row[j][x]=y;}
 size_t big=0;for(;big<nu&&U[big].s*C>=N;big++){u32 m=U[big].m;if(cl[m]!=65535)continue;if(nr>=65000)return 4;rep[nr]=big;
  for(int j=0;j<nb;j++){u32 y[6];for(int a=0;a<A;a++)y[a]=row[j][m>>(B*a)&((1u<<B)-1)];for(int i=0;i<na;i++){u32 x=0;for(int a=0;a<A;a++)x|=y[a]<<(B*pa[i][a]);if(cl[x]==65535){cl[x]=nr;orb++;}}}nr++;}
 for(size_t i=0;i<big;i++)U[i].c=cl[U[i].m];free(cl);
 printf("# %dx%dx%d N=%d: rectangles %d, layers from %d cells, usable %zu, of them possible first %zu (orbits %zu), classes %d, setup %.1f s\n",A,B,C,N,R,lo,nu,big,orb,nr,now()-T0);
 if(orb!=big)return 5;
 int done=0,to=0,found=0;u64 nodes=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:done,to,found,nodes)
 for(int i=from;i<nr;i+=step){double t=now();I f=U[rep[i]];S z={0};z.lim=t+per;z.st[C-1]=f.m;int left=N-f.s,room=R-f.r,r=0;
  if(f.s<=cap[1]&&need[C-1][left][f.s]<=room){size_t a=pos(U,nu,f.s),e=pos(U,nu,smallest(C-1,left,f.s)-1),n=0;
   for(size_t j=a;j<e;j++)n+=U[j].c>=i&&U[j].r<=room&&!clash(U[j].p,f.p);
   I*L=malloc(sizeof(I)*(n+1));if(!L){puts("no memory");exit(3);}n=0;for(size_t j=a;j<e;j++)if(U[j].c>=i&&U[j].r<=room&&!clash(U[j].p,f.p))L[n++]=U[j];
   r=rec(&z,C-1,left,f.s,room,L,n);free(L);}
  for(int k=0;k<14;k++)free(z.buf[k]);nodes+=z.nodes;if(r)found++;else if(z.to)to++;else done++;
  #pragma omp critical
  {printf("%d %d %d %lu %.1f %s",i,f.s,f.r,(unsigned long)z.nodes,now()-t,r?"YES":z.to?"INCOMPLETE":"NO");if(r)for(int k=C-1;k>=0;k--)printf(" %u",z.st[k]);puts("");}}
 printf("# RESULT %dx%dx%d N=%d: NO %d YES %d INCOMPLETE %d of %d classes (from %d step %d), nodes %lu, %.1f s\n",A,B,C,N,done,found,to,nr,from,step,(unsigned long)nodes,now()-T0);}
