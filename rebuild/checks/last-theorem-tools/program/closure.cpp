// closure.cpp: which modules lie at or below a Lean text, out of tables of import lists
// build: g++ -O2 -std=c++17 -pthread -o closure closure.cpp       use: closure TABLE THREADS OUT ROOTS IMP1 [IMP2 ..]
// TABLE  module TAB file (may hold more than is needed)   ROOTS  a .lean text (its import lines) or a list of module names, one a line
// IMPn   lines "module TAB import,import,.." (imports.lean writes them; library modules are passed over); if two files name one module, the LATER file counts
// OUT.tsv      module TAB file, exactly what hangs on the roots, in the order of TABLE
// OUT.norow    imported names that are neither in TABLE nor in the library TAB one importer      OUT.noimp  modules reached whose import list no IMP file holds
// OUT.tops     the roots that no reached module imports
// last line: CLOSURE_DONE WHOLE (nothing without a row, nothing without an import list) or CLOSURE_DONE NOT WHOLE
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <map>
#include <chrono>
#include <fcntl.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
static bool lib(const char*m,size_t L){ static const char*P[]={"Init","Std","Lean","Lake","Mathlib","Batteries","Qq","Aesop","ProofWidgets","ImportGraph","LeanSearchClient","Plausible","Cli"}; for(auto p:P){size_t n=strlen(p); if(L>=n&&!memcmp(m,p,n)&&(L==n||m[n]=='.'))return true;} return false; }
static inline u64 mix(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ULL; h^=h>>32; h*=0xd6e8feb86659fd93ULL; h^=h>>32; return h; }
static inline u64 hs(const char*p,size_t n){ u64 h=n; while(n>=8){ u64 v; memcpy(&v,p,8); h=mix(h^v)*0x9E3779B97F4A7C15ULL; p+=8; n-=8; } u64 v=0; memcpy(&v,p,n); return mix(h^v^((u64)n<<56)); }
struct Map{const char*p=nullptr;size_t n=0;}; static Map mp(const char*f){ Map m; int fd=open(f,O_RDONLY); if(fd<0)return m; struct stat s; if(!fstat(fd,&s)&&s.st_size){ void*q=mmap(0,s.st_size,PROT_READ,MAP_PRIVATE,fd,0); if(q!=MAP_FAILED){m.p=(char*)q;m.n=s.st_size; madvise(q,s.st_size,MADV_WILLNEED);} } close(fd); return m; }
struct Row{u64 off;u32 ml,rl;};
int main(int c,char**v){ if(c<6){ fprintf(stderr,"use: closure TABLE THREADS OUT ROOTS IMP1 [IMP2 ..]\n"); return 2; } int T=atoi(v[2]); string O=v[3]; double t0=now(); Map M=mp(v[1]); if(!M.p){ fprintf(stderr,"no table\n"); return 2; }
  auto par=[&](auto f){ vector<thread> th; for(int t=0;t<T;t++)th.emplace_back(f,t); for(auto&x:th)x.join(); };
  auto cuts=[&](const Map&m){ vector<size_t> z(T+1); for(int t=0;t<=T;t++){ size_t x=t==T?m.n:m.n/T*t; if(t&&t<T){ const char*q=(const char*)memchr(m.p+x,'\n',m.n-x); x=q?q-m.p+1:m.n; } z[t]=x; } return z; };
  vector<vector<Row>> R(T); auto z=cuts(M); par([&](int t){ size_t i=z[t],e=z[t+1]; while(i<e){ const char*p=M.p+i,*q=(const char*)memchr(p,'\n',e-i); size_t n=q?q-p:e-i; const char*a=(const char*)memchr(p,'\t',n); if(a)R[t].push_back({(u64)i,(u32)(a-p),(u32)n}); i+=n+1; } });
  vector<size_t> ba(T+1,0); for(int t=0;t<T;t++)ba[t+1]=ba[t]+R[t].size(); size_t N=ba[T]; vector<Row> A(N); par([&](int t){ copy(R[t].begin(),R[t].end(),A.begin()+ba[t]); vector<Row>().swap(R[t]); });
  size_t C=1; while(C<N*2)C<<=1; vector<atomic<u32>> H(C); par([&](int t){ for(size_t i=C/T*t,e=t==T-1?C:C/T*(t+1);i<e;i++)H[i].store(0,memory_order_relaxed); }); atomic<size_t> twice{0};
  par([&](int t){ for(size_t i=N/T*t,e=t==T-1?N:N/T*(t+1);i<e;i++){ size_t h=hs(M.p+A[i].off,A[i].ml)&(C-1); for(;;){ u32 x=0; if(H[h].compare_exchange_strong(x,(u32)(i+1)))break; if(A[x-1].ml==A[i].ml&&!memcmp(M.p+A[x-1].off,M.p+A[i].off,A[i].ml)){ twice++; break; } h=(h+1)&(C-1); } } });
  auto find=[&](const char*p,size_t n)->long{ size_t h=hs(p,n)&(C-1); for(;;){ u32 r=H[h].load(memory_order_relaxed); if(!r)return -1; const Row&a=A[r-1]; if(a.ml==n&&!memcmp(M.p+a.off,p,n))return r-1; h=(h+1)&(C-1); } };
  fprintf(stderr,"table %zu rows, names twice %zu, %.0f s\n",N,(size_t)twice,now()-t0);
  // for every module the place of its line: file number and offset; the later file wins
  int F=c-5; vector<Map> I(F); vector<atomic<u64>> L(N); par([&](int t){ for(size_t i=N/T*t,e=t==T-1?N:N/T*(t+1);i<e;i++)L[i].store(0,memory_order_relaxed); });
  for(int f=0;f<F;f++){ I[f]=mp(v[5+f]); if(!I[f].p){ fprintf(stderr,"no import lists in %s\n",v[5+f]); return 2; } auto y=cuts(I[f]); atomic<size_t> ln{0},hit{0}; par([&](int t){ size_t i=y[t],e=y[t+1],a1=0,b1=0; const char*P=I[f].p; while(i<e){ const char*p=P+i,*q=(const char*)memchr(p,'\n',e-i); size_t n=q?q-p:e-i; const char*a=(const char*)memchr(p,'\t',n); if(a){ a1++; long k=find(p,a-p); if(k>=0){ b1++; u64 w=((u64)(f+1)<<48)|(u64)i, o=L[k].load(); while((o>>48)<=(u64)(f+1)&&!L[k].compare_exchange_weak(o,w)){} } } i+=n+1; } ln+=a1; hit+=b1; }); fprintf(stderr,"import lists %s: lines %zu, of modules of the table %zu, %.0f s\n",v[5+f],(size_t)ln,(size_t)hit,now()-t0); }
  vector<atomic<u8>> seen(N); par([&](int t){ for(size_t i=N/T*t,e=t==T-1?N:N/T*(t+1);i<e;i++)seen[i].store(0,memory_order_relaxed); });
  vector<atomic<u8>> below(N); par([&](int t){ for(size_t i=N/T*t,e=t==T-1?N:N/T*(t+1);i<e;i++)below[i].store(0,memory_order_relaxed); }); vector<u32> rootv;
  mutex mu; map<string,string> norow; vector<u32> cur; size_t roots=0; { Map R0=mp(v[4]); if(!R0.p){ fprintf(stderr,"no roots\n"); return 2; } bool txt=strlen(v[4])>5&&!strcmp(v[4]+strlen(v[4])-5,".lean"); for(size_t i=0;i<R0.n;){ const char*p=R0.p+i,*q=(const char*)memchr(p,'\n',R0.n-i); size_t n=q?q-p:R0.n-i; i+=n+1; string s(p,n); if(txt){ if(s.compare(0,7,"import "))continue; s=s.substr(7); } size_t e=s.find_first_of(" \t\r"); if(e!=string::npos)s=s.substr(0,e); if(s.empty()||s[0]=='#'||lib(s.data(),s.size()))continue; roots++; long k=find(s.data(),s.size()); if(k<0)norow.emplace(s,"(root)"); else if(!seen[k].exchange(1)){ cur.push_back(k); rootv.push_back(k); } } }
  vector<string> noimp; atomic<size_t> edges{0}; size_t total=cur.size(); int lev=0;
  while(!cur.empty()){ vector<vector<u32>> nx(T); atomic<size_t> a{0}; par([&](int t){ size_t ed=0; for(;;){ size_t i=a.fetch_add(512); if(i>=cur.size())break; for(size_t j=i;j<min(cur.size(),i+512);j++){ u32 id=cur[j]; u64 w=L[id].load(memory_order_relaxed); if(!w){ lock_guard<mutex> g(mu); noimp.emplace_back(M.p+A[id].off,A[id].ml); continue; } const Map&m=I[(w>>48)-1]; const char*p=m.p+(w&0xFFFFFFFFFFFFull); const char*e=(const char*)memchr(p,'\n',m.p+m.n-p); if(!e)e=m.p+m.n; p=(const char*)memchr(p,'\t',e-p)+1; while(p<e){ const char*q=(const char*)memchr(p,',',e-p); if(!q)q=e; size_t n=q-p; if(n&&!lib(p,n)){ ed++; long k=find(p,n); if(k<0){ lock_guard<mutex> g(mu); norow.emplace(string(p,n),string(M.p+A[id].off,A[id].ml)); } else { if(!below[k].load(memory_order_relaxed))below[k].store(1,memory_order_relaxed); if(!seen[k].load(memory_order_relaxed)&&!seen[k].exchange(1))nx[t].push_back(k); } } p=q+1; } } } edges+=ed; });
    cur.clear(); for(auto&x:nx)cur.insert(cur.end(),x.begin(),x.end()); total+=cur.size(); lev++; }
  fprintf(stderr,"walk done: %zu modules, %d levels, %.0f s\n",total,lev,now()-t0);
  FILE*o=fopen((O+".tsv").c_str(),"w"),*n1=fopen((O+".norow").c_str(),"w"),*n2=fopen((O+".noimp").c_str(),"w"); if(!o||!n1||!n2)return 2; size_t G=1u<<20; for(size_t a=0;a<N;a+=G*T){ vector<string> S(T); par([&](int t){ size_t i=a+G*t,e=min(N,i+G); for(;i<e;i++)if(seen[i].load(memory_order_relaxed)){ S[t].append(M.p+A[i].off,A[i].rl); S[t]+='\n'; } }); for(auto&s:S)if(fwrite(s.data(),1,s.size(),o)!=s.size()){ fprintf(stderr,"WRITE ERROR\n"); return 3; } }
  for(auto&x:norow)fprintf(n1,"%s\t%s\n",x.first.c_str(),x.second.c_str()); sort(noimp.begin(),noimp.end()); for(auto&x:noimp)fprintf(n2,"%s\n",x.c_str()); if(fclose(o)||fclose(n1)||fclose(n2)){ fprintf(stderr,"WRITE ERROR\n"); return 3; }
  { FILE*q=fopen((O+".tops").c_str(),"w"); size_t nt=0; if(!q)return 2; for(u32 k:rootv)if(!below[k].load(memory_order_relaxed)){ fprintf(q,"%.*s\n",(int)A[k].ml,M.p+A[k].off); nt++; } if(fclose(q))return 3; printf("TOPS %zu of %zu roots with a row\n",nt,rootv.size()); }
  printf("CLOSURE roots %zu modules %zu imports followed %zu | without a row %zu | without an import list %zu | table rows not reached %zu, %.0f s\n",roots,total,(size_t)edges,norow.size(),noimp.size(),N-total,now()-t0); printf("CLOSURE_DONE %s\n",norow.empty()&&noimp.empty()?"WHOLE":"NOT WHOLE"); return norow.empty()&&noimp.empty()?0:1; }
