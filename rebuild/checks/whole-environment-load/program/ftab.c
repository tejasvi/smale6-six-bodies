// ftab.c: builds the two name tables of a Lean 4.35 environment with many threads:
//   T1 : Std.HashMap Name ConstantInfo   (Kernel.Environment.constants, map of the imported part)
//   T2 : Std.HashMap Name ModuleIdx      (const2ModIdx)
// They are entry by entry what the loops of Lean.finalizeImport make: the same number of slots (given by the caller), the same slot for every name (scrambleHash, mkIdx), the entries of a slot in the same order (AssocList.cons at the head, modules in
// order, names of a module in order, extraConstNames of the module after its constNames), the same key and value objects. A name that is there already is not entered again (getThenInsertIfNew?, insertIfNew); it is noted (dup) and judged in Lean afterwards.
// All new objects have reference count 0 (as after Runtime.markPersistent, which Lean calls for an environment that stays); they are never freed. ft_same compares a table with one that Lean's own functions have built.
#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include "fp.h"
typedef uint64_t u64; typedef uint32_t u32; typedef lean_object obj;
#define P 256            /* partitions = lowest 8 bits of the scrambled hash; both tables have at least 256 slots */
#define NIL ((obj*)1)    /* AssocList.nil = box(0) */
#define CH 512           /* modules a chunk */
typedef struct { u64 h; obj *nm, *ci; u64 mod; } Ent;                      /* ci = NULL: only for T2 (extraConstNames) */
typedef struct { obj *node, *ci, *nm; u64 mod; } Dup;                      /* a second declaration: the node that is there, the new constant */
typedef struct { Dup *d; size_t n, cap; } DupL;
typedef struct { char *p, *e; } Arena;
typedef struct { Ent *a; size_t n, cap; Ent *o; size_t ocap; u32 off[P + 1]; } Chunk;
// FASTCHECK_SMALL=3: the entries of a module, made by the reader of the file (fmap.c, prep): n entries of 64 bytes side by side (entry, head of the name); n = ~0: none made, take them from the module data
typedef struct Pre { char *e; u64 n; } Pre;
typedef struct { size_t nb1, nb2; int T, Tg; obj *A1, *A2; obj **b1, **b2; u64 s1[P], s2[P], seen[P], extra[P]; DupL dl[P]; Arena *ar; double t0, tA, tB; u64 mods; size_t bytes; char *nr; u32 *hr; atomic_size_t np; size_t ncap; int one, sm; const struct Pre *pre; obj **pv[P]; u64 K, c; char *lp[4096]; atomic_size_t nlp; size_t nold; struct { char *a, *e, *copy; } *old; unsigned char *pf[P]; /* FASTCHECK_PARTS: number of parts, the part that is made now; the blocks of the library's entries */ } FT;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static void die(const char *s) { fprintf(stderr, "ftab: %s\n", s); fflush(stderr); _exit(70); }
// The wish address lies above 128 TiB: on a processor with 57-bit addresses the large blocks go there, away from the module files; on others the kernel ignores the wish and takes the next free place
#define HIGH ((void*)(1ull << 52))
extern int g1_change(size_t c, const u64 *e, u64 k, u64 v); extern int g1_old(size_t c, u64 a);   // fmap.c: FASTCHECK_STAGES
extern int g1_share;   // fmap.c: 1 = the table is made in memory that child processes will share
static void *big(size_t n) { void *p = mmap(HIGH, n, PROT_READ | PROT_WRITE, (g1_share ? MAP_SHARED : MAP_PRIVATE) | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) die("no memory"); madvise(p, n, MADV_HUGEPAGE); return p; }
static inline u64 scr(u64 h) { u64 f = h ^ (h >> 32); return f ^ (f >> 16); }
static inline u64 nh(obj *n) { return lean_is_scalar(n) ? 1723 : lean_name_hash_ptr(n); }
static inline obj **flds(obj *o) { return ((lean_ctor_object*)o)->m_objs; }
static inline size_t asz(obj *a) { return ((lean_array_object*)a)->m_size; }
static inline obj **adt(obj *a) { return ((lean_array_object*)a)->m_data; }
typedef struct { FT *f; int t; void *x; void (*fn)(FT*, int, void*); } Job;
static void *run(void *v) { Job *j = v; j->fn(j->f, j->t, j->x); return 0; }
static void parn(FT *f, int T, void (*fn)(FT*, int, void*), void *x) { pthread_t th[1024]; Job j[1024]; for (int i = 0; i < T; i++) { j[i] = (Job){f, i, x, fn}; if (pthread_create(&th[i], 0, run, &j[i])) die("no thread"); } for (int i = 0; i < T; i++) pthread_join(th[i], 0); }
static void par(FT *f, void (*fn)(FT*, int, void*), void *x) { parn(f, f->T, fn, x); }

static obj *mkarr(size_t nb, obj ***d) { lean_array_object *a = big(sizeof(lean_array_object) + 8 * nb); a->m_header.m_rc = 0; a->m_header.m_cs_sz = 0; a->m_header.m_other = 0; a->m_header.m_tag = LeanArray; a->m_size = nb; a->m_capacity = nb; *d = a->m_data; return (obj*)a; }
static void fill(FT *f, int t, void *x) { (void)x; for (int k = 0; k < 2; k++) { obj **b = k ? f->b2 : f->b1; size_t n = k ? f->nb2 : f->nb1, lo = n / f->T * t, hi = t == f->T - 1 ? n : n / f->T * (t + 1); for (size_t i = lo; i < hi; i++) b[i] = NIL; } }
// All entries (AssocList.cons, 32 bytes) lie in one region that is reserved at the start (tables are made for at most 3/4 entries a slot, as Lean makes them); a thread takes pieces of it. Beside it stands a mark of 32 bits for every entry, made from the hash of its name: only an entry with the same mark can have the same name, so the look for a doubled name need not touch the names of other modules, which lie all over the files. The marks are given back when the tables are done.
// FASTCHECK_SMALL (only with the first table alone): the key of an entry is a copy of the 32 bytes of the Name object (header, prefix, last part, hash), standing right behind the entry; prefix and last part still point into the file. For Lean it is the same name (same hash, same parts), but walking through a slot then never touches the module files, which lie all over the disk: the names need not stay in memory. No marks are needed, the hash is in the copy; so the pieces need not lie side by side, each is asked for when it is needed (between the module files there may be no free place for one large block).
#define PIECE (1ull << 20)
#define UNIT(f) ((f)->sm ? 64ull : 32ull)
static inline u32 mark(u64 h) { return (u32)((h * 0x9E3779B97F4A7C15ull) >> 32); }
LEAN_EXPORT size_t ft_new(size_t nb1, size_t nb2, size_t T, size_t io, size_t room) { int one = nb2 == 0; if (one) nb2 = P; /* nb2 = 0: only the first table; the second stays an empty map of 256 slots */ if (nb1 < P || nb2 < P || (nb1 & (nb1 - 1)) || (nb2 & (nb2 - 1)) || T < 1 || T > 1024) die("bad sizes"); FT *f = calloc(1, sizeof(FT)); f->nb1 = nb1; f->nb2 = nb2; f->one = one; f->K = 1; f->T = (int)T; f->Tg = io < 1 ? 1 : io > 1024 ? 1024 : (int)io; f->t0 = now(); f->A1 = mkarr(nb1, &f->b1); f->A2 = mkarr(nb2, &f->b2); f->ar = calloc(T, sizeof(Arena)); f->ncap = (room + PIECE - 1) / PIECE + 2 * T; /* room = the number of entries that the tables are made for (3/4 of Lean's slots), given by the caller; it does not follow the number of slots, which FASTCHECK_SLOTS can make smaller */ const char *sm = getenv("FASTCHECK_SMALL"); f->sm = one && sm && *sm >= '1' && *sm <= '3'; f->nr = f->sm ? 0 : big(UNIT(f) * PIECE * f->ncap); f->hr = f->sm ? 0 : big(4ull * PIECE * f->ncap); par(f, fill, 0); return (size_t)f; }

typedef struct { obj *md, *ir; size_t lo, hi; Chunk *c; size_t nc; atomic_size_t k; } Batch;
static inline void put(Chunk *c, u64 h, obj *nm, obj *ci, u64 m) { if (c->n == c->cap) { c->cap = c->cap ? 2 * c->cap : 65536; c->a = realloc(c->a, c->cap * sizeof(Ent)); if (!c->a) die("no memory for a chunk"); } c->a[c->n++] = (Ent){h, nm, ci, m}; }
static void gather(FT *f, int t, void *x) { (void)t; Batch *b = x; for (;;) { size_t k = atomic_fetch_add(&b->k, 1); if (k >= b->nc) break; Chunk *c = &b->c[k]; c->n = 0; size_t lo = b->lo + k * CH, hi = lo + CH < b->hi ? lo + CH : b->hi;
    for (size_t m = lo; m < hi; m++) { if (f->pre && f->pre[m].n != ~0ull) { char *y = f->pre[m].e; for (u64 i = 0; i < f->pre[m].n; i++, y += 64) put(c, nh((obj*)(y + 32)), (obj*)(y + 32), flds((obj*)y)[1], m); continue; } obj *d = adt(b->md)[m], *e = adt(b->ir)[m], *ns = flds(d)[1], *cs = flds(d)[2], *xs = flds(e)[3]; size_t n = asz(ns); if (asz(cs) != n) die("constNames and constants differ in length"); obj **np = adt(ns), **cp = adt(cs);
      for (size_t i = 0; i < n; i++) { if (i + 6 < n) __builtin_prefetch((char*)np[i + 6] + 24); if (f->K > 1 && (scr(nh(np[i])) & (f->K - 1)) != f->c) continue; put(c, nh(np[i]), np[i], cp[i], m); } size_t q = f->one ? 0 : asz(xs); obj **xp = adt(xs); for (size_t i = 0; i < q; i++) put(c, nh(xp[i]), xp[i], 0, m); }
    if (c->ocap < c->n) { c->ocap = c->n + c->n / 4; free(c->o); c->o = malloc(c->ocap * sizeof(Ent)); if (!c->o) die("no memory for a chunk"); } u32 cnt[P + 1]; memset(cnt, 0, sizeof cnt); if (c->n >> 32) die("chunk too large"); for (size_t i = 0; i < c->n; i++) cnt[(scr(c->a[i].h) & (P - 1)) + 1]++; for (int i = 0; i < P; i++) cnt[i + 1] += cnt[i]; memcpy(c->off, cnt, sizeof cnt); for (size_t i = 0; i < c->n; i++) c->o[cnt[scr(c->a[i].h) & (P - 1)]++] = c->a[i]; } }
#define MARK(f, l) (f)->hr[((char*)(l) - (f)->nr) >> 5]
static inline obj *node(FT *f, Arena *a, obj *k, obj *v, obj *tl, u32 g) { if (a->p == a->e) { size_t i = atomic_fetch_add(&f->np, 1); if (i >= f->ncap) die("more entries than the tables are made for"); a->p = f->sm ? big(UNIT(f) * PIECE) : f->nr + UNIT(f) * PIECE * i; a->e = a->p + UNIT(f) * PIECE; if (f->K > 1) { size_t q = atomic_fetch_add(&f->nlp, 1); if (q >= 4096) die("too many blocks of library entries"); f->lp[q] = a->p; } } lean_ctor_object *o = (lean_ctor_object*)a->p; a->p += UNIT(f); if (!f->sm) MARK(f, o) = g; else if (!lean_is_scalar(k)) { if (lean_ctor_num_objs(k) != 2 || (lean_ptr_tag(k) != 1 && lean_ptr_tag(k) != 2)) die("a name of another shape"); k = memcpy((char*)o + 32, k, 32); } o->m_header.m_rc = 0; o->m_header.m_cs_sz = 32; o->m_header.m_other = 3; o->m_header.m_tag = 1; o->m_objs[0] = k; o->m_objs[1] = v; o->m_objs[2] = tl; return (obj*)o; }
static inline obj *look(FT *f, obj *l, obj *nm, u64 h, u32 g) { for (; !lean_is_scalar(l); l = flds(l)[2]) { if (!f->sm && MARK(f, l) != g) continue; obj *k = flds(l)[0]; if (k == nm || (nh(k) == h && lean_name_eq(k, nm))) return l; } return 0; }
// Two-pass mode: an entry with the same hash is taken for the same name when the second number (fp.h) is the same as well. So the text of a new name need not be read from its file: some names stand in a million modules, and each of them would cost a wait for the disk, one after another. The number of a new name was made by the reader of the file and lies in the place of its tail; that of the standing entry is made here from its parts.
// Should two different names ever agree in both numbers, one of them would not be in the table, and the look-up of every declared name (Lean's own, by the texts) would say LOST.
static u64 fpof(obj *k) { obj *c[FPDEEP]; int n = 0; u64 y = FP0; for (; !lean_is_scalar(k); k = flds(k)[0]) { if (n == FPDEEP) die("a name with too many parts"); c[n++] = k; } while (n--) { obj *z = flds(c[n])[1]; if (lean_ptr_tag(c[n]) == 1) y = fp_name(y, 1, lean_string_cstr(z), lean_string_size(z)); else { u64 v = lean_is_scalar(z) ? (u64)z : 0; y = fp_name(y, 2, (const char*)&v, 8); } } return y; }
static inline obj *look3(FT *f, obj *l, const Ent *e) { u64 y = 0; int have = 0; for (; !lean_is_scalar(l); l = flds(l)[2]) { obj *k = flds(l)[0]; if (k == e->nm) return l; if (nh(k) != e->h || lean_is_scalar(k) || lean_is_scalar(e->nm)) continue; if (!have) { y = f->pre[e->mod].n != ~0ull ? (u64)flds((obj*)((char*)e->nm - 32))[2] : fpof(e->nm); have = 1; } if (fpof(k) == y) return l; } return 0; }
static void enter(FT *f, int t, void *x) { Batch *b = x; Arena *a = &f->ar[t]; u64 M1 = f->nb1 - 1, M2 = f->nb2 - 1; for (;;) { size_t p = atomic_fetch_add(&b->k, 1); if (p >= P) break;
    for (size_t k = 0; k < b->nc; k++) { Chunk *c = &b->c[k]; Ent *e = c->o + c->off[p], *z = c->o + c->off[p + 1]; for (; e < z; e++) {
        if (e + 24 < z) { u64 s = scr(e[24].h); __builtin_prefetch(&f->b1[s & M1], 1); __builtin_prefetch(&f->b2[s & M2], 1); } if (e + 12 < z) { u64 s = scr(e[12].h); obj *q = f->b1[s & M1], *r = f->b2[s & M2]; if (!lean_is_scalar(q)) { __builtin_prefetch(q); if (!f->sm) __builtin_prefetch(&MARK(f, q)); } if (!f->sm && !lean_is_scalar(r)) { __builtin_prefetch(r); __builtin_prefetch(&MARK(f, r)); } if (f->pre) __builtin_prefetch(e[12].nm, 1); else if (f->sm) __builtin_prefetch(e[12].nm); }
        u64 s = scr(e->h); u32 mk = mark(e->h); if (e->ci) { f->seen[p]++; obj **w = &f->b1[s & M1], *g = f->pre ? look3(f, *w, e) : look(f, *w, e->nm, e->h, mk); if (!g) { if (f->pre && f->pre[e->mod].n != ~0ull) { obj *y = (obj*)((char*)e->nm - 32); flds(y)[2] = *w; *w = y; } else *w = node(f, a, e->nm, e->ci, *w, mk); f->s1[p]++; } else { DupL *d = &f->dl[p]; if (d->n == d->cap) { d->cap = d->cap ? 2 * d->cap : 64; d->d = realloc(d->d, d->cap * sizeof(Dup)); if (!d->d) die("no memory for doubles"); } d->d[d->n++] = (Dup){g, e->ci, e->nm, e->mod}; } } else f->extra[p]++;
        if (f->one) continue; obj **w = &f->b2[s & M2]; if (!look(f, *w, e->nm, e->h, mk)) { *w = node(f, a, e->nm, lean_box(e->mod), *w, mk); f->s2[p]++; } } } } }
LEAN_EXPORT size_t ft_pre(size_t h, size_t p) { ((FT*)h)->pre = (const Pre*)p; return 1; }
// modules lo <= i < hi of the arrays (ModuleData for the constants, ModuleData for the IR); must be called with rising ranges
LEAN_EXPORT size_t ft_add(size_t h, b_lean_obj_arg md, b_lean_obj_arg ir, size_t lo, size_t hi) { FT *f = (FT*)h; if (hi > asz(md) || asz(md) != asz(ir)) die("range"); size_t per = 512; /* a quarter of a million modules at a time: 5 to 20 GB of working blocks */ Chunk *C = calloc(per, sizeof(Chunk)); for (size_t a = lo; a < hi; a += per * CH) { Batch b; b.md = md; b.ir = ir; b.lo = a; b.hi = a + per * CH < hi ? a + per * CH : hi; b.c = C; b.nc = (b.hi - b.lo + CH - 1) / CH; double t = now(); atomic_store(&b.k, 0); parn(f, f->Tg, gather, &b); double u = now(); atomic_store(&b.k, 0); par(f, enter, &b); double v = now(); f->tA += u - t; f->tB += v - u; f->mods += b.hi - b.lo; u64 s = 0; for (int i = 0; i < P; i++) s += f->seen[i]; fprintf(stderr, "ftab %.1f s: modules %llu, names %llu (read %.1f s, entered %.1f s)\n", v - f->t0, (unsigned long long)f->mods, (unsigned long long)s, f->tA, f->tB); fflush(stderr); }
  for (size_t i = 0; i < per; i++) { free(C[i].a); free(C[i].o); } free(C); return hi - lo; }
// counts: 0 names seen (with ci), 1 entries of T1, 2 entries of T2, 3 doubles, 4 extra names
LEAN_EXPORT size_t ft_count(size_t h, size_t w) { FT *f = (FT*)h; u64 s = 0; for (int i = 0; i < P; i++) s += w == 0 ? f->seen[i] : w == 1 ? f->s1[i] : w == 2 ? f->s2[i] : w == 3 ? f->dl[i].n : f->extra[i]; return s; }
LEAN_EXPORT size_t ft_dupn(size_t h, size_t p) { return ((FT*)h)->dl[p].n; }
LEAN_EXPORT size_t ft_dupmod(size_t h, size_t p, size_t i) { return ((FT*)h)->dl[p].d[i].mod; }
LEAN_EXPORT lean_obj_res ft_dupci(size_t h, size_t p, size_t i) { obj *o = ((FT*)h)->dl[p].d[i].ci; lean_inc(o); return o; }
LEAN_EXPORT lean_obj_res ft_dupval(size_t h, size_t p, size_t i) { obj *o = flds(((FT*)h)->dl[p].d[i].node)[1]; lean_inc(o); return o; }   // the value that stands in the table now
// an entry that was made in the first stage: 1 = it lies in one of its pieces (fmap.c), 2 = in its blocks of library names
static int oldnode(FT *f, size_t c, char *g) { if (g1_old(c, (u64)g)) return 1; for (size_t q = 0; q < f->nold; q++) if (g >= f->old[q].a && g < f->old[q].e) return 2; return 0; }
// For every doubled name of partition p, in the order of the modules: the constant of the occurrence before it (for the second occurrence of a name: the constant that stands in the table). To be called before the first ft_dupset. Only the addresses of the table's nodes are compared here, no module file is touched
// from = the number of the first one that is asked for (FASTCHECK_STAGES: those before it were judged and set in the first stage; the node of the table holds the constant of the last of them)
LEAN_EXPORT size_t ft_duplink(size_t h, size_t p, size_t from) { FT *f = (FT*)h; DupL *d = &f->dl[p]; size_t n = d->n, c = 64; if (n <= from) return 0; while (c < 2 * (n - from)) c *= 2;
  size_t *t = calloc(c, sizeof *t); obj **v = malloc(n * sizeof *v); unsigned char *w = f->old ? calloc(n, 1) : 0; if (!t || !v || (f->old && !w)) die("no memory for doubles");   // t: open addressing, node -> 1 + number of its last occurrence so far
  for (size_t i = from; i < n; i++) { obj *g = d->d[i].node; size_t j = (size_t)(((u64)g >> 4) * 0x9e3779b97f4a7c15ull >> 20) & (c - 1); while (t[j] && d->d[t[j] - 1].node != g) j = (j + 1) & (c - 1); v[i] = t[j] ? d->d[t[j] - 1].ci : flds(g)[1]; if (w && !t[j]) w[i] = oldnode(f, p & (f->K - 1), (char*)g); t[j] = i + 1; }
  free(t); free(f->pv[p]); f->pv[p] = v; free(f->pf[p]); f->pf[p] = w; return n - from; }
// FASTCHECK_STAGES, second stage: not 0 = doubled name i of partition p is the first one of this stage whose name stands in the table since the first stage (2: in an entry of a library name); ft_dupprev is then the constant that the first stage has left there
LEAN_EXPORT size_t ft_dupfirst(size_t h, size_t p, size_t i) { FT *f = (FT*)h; return f->pf[p] ? f->pf[p][i] : 0; }
LEAN_EXPORT lean_obj_res ft_dupprev(size_t h, size_t p, size_t i) { obj *o = ((FT*)h)->pv[p][i]; lean_inc(o); return o; }
// FASTCHECK_PARTS=K (2, 4, 8 or 16; see fmap.c): the names go into the table in K rounds. The part of a name is given by the lowest bits of the number from which Lean's HashMap takes its slot (scr), so round c makes the lists of the slots c, c + K, c + 2K, .. and no other; the table is made of the same entries in the same order as in one round. ft_part comes before ft_add of the round
LEAN_EXPORT size_t ft_part(size_t h, size_t K, size_t c) { FT *f = (FT*)h; if (K < 1 || K > 16 || (K & (K - 1)) || c >= K || (K > 1 && !f->sm)) die("parts"); f->K = K; f->c = c; f->mods = 0; return 1; }
// only the address of the constant that stands in the table for this doubled name; the constant is not touched
LEAN_EXPORT size_t ft_dupvaddr(size_t h, size_t p, size_t i) { return (size_t)flds(((FT*)h)->dl[p].d[i].node)[1]; }
LEAN_EXPORT size_t ft_dupset(size_t h, size_t p, size_t i) { FT *f = (FT*)h; Dup *d = &f->dl[p].d[i]; if (f->old) g1_change(p & (f->K - 1), (const u64*)d->node, (u64)d->nm, (u64)d->ci); flds(d->node)[0] = d->nm; flds(d->node)[1] = d->ci; return 1; }   // as HashMap.insert on a name that is there: key and value are replaced in place; both lie in module files (count 0)
typedef struct { obj *md, *ir; atomic_size_t k; _Atomic u64 a, b; int T; } Sz;
static void *szrun(void *v) { Sz *z = v; size_t n = asz(z->md); u64 a = 0, b = 0; for (;;) { size_t k = atomic_fetch_add(&z->k, 1024); if (k >= n) break; for (size_t i = k; i < k + 1024 && i < n; i++) { a += asz(flds(adt(z->md)[i])[2]); b += asz(flds(adt(z->ir)[i])[3]); } } atomic_fetch_add(&z->a, a); atomic_fetch_add(&z->b, b); return 0; }
// sums over all modules: which = 0 number of constants, 1 number of extra names (as numPrivateConsts and numExtraConsts in finalizeImport)
LEAN_EXPORT size_t ft_sizes(b_lean_obj_arg md, b_lean_obj_arg ir, size_t which, size_t T) { Sz z; z.md = (obj*)md; z.ir = (obj*)ir; atomic_store(&z.k, 0); atomic_store(&z.a, 0); atomic_store(&z.b, 0); if (T > 1024) T = 1024; pthread_t th[1024]; for (size_t i = 0; i < T; i++) if (pthread_create(&th[i], 0, szrun, &z)) die("no thread"); for (size_t i = 0; i < T; i++) pthread_join(th[i], 0); return which ? z.b : z.a; }
static obj *raw(obj *A, u64 n) { obj *o = lean_alloc_ctor(0, 2, 0); lean_ctor_set(o, 0, lean_usize_to_nat(n)); lean_ctor_set(o, 1, A); return o; }
LEAN_EXPORT lean_obj_res ft_fin(size_t h) { FT *f = (FT*)h; if (f->hr) { munmap(f->hr, 4ull * PIECE * f->ncap); f->hr = 0; } obj *r = lean_alloc_ctor(0, 2, 0); lean_ctor_set(r, 0, raw(f->A1, ft_count(h, 1))); lean_ctor_set(r, 1, raw(f->A2, ft_count(h, 2))); return r; }
// 0 = the two hash tables (objects of Std.HashMap) have the same size, the same number of slots, and in every slot the same list: same keys, same values, same order (objects compared by address, boxed numbers by value); else the number of slots that differ
LEAN_EXPORT size_t ft_same(b_lean_obj_arg a, b_lean_obj_arg b) { obj *x = flds((obj*)a)[1], *y = flds((obj*)b)[1]; if (lean_obj_tag((obj*)a) != 0 || lean_ctor_num_objs((obj*)a) != 2 || lean_obj_tag(x) != LeanArray) return (size_t)-3; if (flds((obj*)a)[0] != flds((obj*)b)[0]) return (size_t)-1; size_t n = asz(x); if (asz(y) != n) return (size_t)-2; size_t bad = 0; obj **p = adt(x), **q = adt(y); for (size_t i = 0; i < n; i++) { obj *u = p[i], *v = q[i]; while (!lean_is_scalar(u) && !lean_is_scalar(v) && flds(u)[0] == flds(v)[0] && flds(u)[1] == flds(v)[1] && lean_obj_tag(u) == lean_obj_tag(v) && lean_ctor_num_objs(u) == lean_ctor_num_objs(v)) { u = flds(u)[2]; v = flds(v)[2]; } if (u != v) bad++; } return bad; }
LEAN_EXPORT size_t ft_slots(b_lean_obj_arg a) { return asz(flds((obj*)a)[1]); }
LEAN_EXPORT size_t ft_addr(b_lean_obj_arg a) { return (size_t)a; }

// a number for the whole table, free of memory addresses: over all slots and places in them (slot, place, hash of the name, module number for T2). Equal numbers of two runs = the same names in the same slots and places with the same module numbers, so the same order of modules and names (up to 64-bit chance). The values of T1 are proven by the look-up
typedef struct { obj **b; size_t n; atomic_size_t k; _Atomic u64 s; size_t K, c; } Dg;
static inline u64 mx(u64 h) { h ^= h >> 32; h *= 0x9E3779B97F4A7C15ull; h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ull; return h ^ (h >> 32); }
static void *dgrun(void *v) { Dg *d = v; u64 s = 0; for (;;) { size_t k = atomic_fetch_add(&d->k, 65536); if (k >= d->n) break; for (size_t i = k; i < k + 65536 && i < d->n; i++) { if (d->K > 1 && i % d->K != d->c) continue; u64 q = 1; for (obj *l = d->b[i]; !lean_is_scalar(l); l = flds(l)[2], q++) s += mx(mx(mx(mx(i + 1) ^ q) + nh(flds(l)[0])) ^ (lean_is_scalar(flds(l)[1]) ? (u64)flds(l)[1] : 7)); } } atomic_fetch_add(&d->s, s); return 0; }
// FASTCHECK_PARTS: only the slots of part c of K; the numbers of all parts added give the number of the whole table
LEAN_EXPORT uint64_t ft_digestp(b_lean_obj_arg a, size_t K, size_t c, size_t T) { obj *x = flds((obj*)a)[1]; Dg d; d.K = K; d.c = c; d.b = adt(x); d.n = asz(x); atomic_store(&d.k, 0); atomic_store(&d.s, 0); pthread_t th[1024]; if (T > 1024) T = 1024; for (size_t i = 0; i < T; i++) if (pthread_create(&th[i], 0, dgrun, &d)) die("no thread"); for (size_t i = 0; i < T; i++) pthread_join(th[i], 0); return d.s; }
LEAN_EXPORT uint64_t ft_digest(b_lean_obj_arg a, size_t T) { return ft_digestp(a, 1, 0, T); }
// a number over everything of part c that does not lie in the pieces of fmap.c: its slots, and the entries of library names. It is made before the look-ups of the part and once more at the end; equal = nobody has changed them in between
typedef struct { FT *f; u64 c; atomic_size_t k; _Atomic u64 s; } Ps;
static void *psrun(void *v) { Ps *d = v; FT *f = d->f; u64 s = 0; const size_t B = 1 << 20; for (;;) { size_t k = atomic_fetch_add(&d->k, B); if (k >= f->nb1) break; size_t z = k + B < f->nb1 ? k + B : f->nb1; for (size_t i = k + d->c; i < z; i += f->K) s += mx(mx(i + 1) ^ (u64)f->b1[i]); } atomic_fetch_add(&d->s, s); return 0; }
LEAN_EXPORT uint64_t ft_partsum(size_t h, size_t c, size_t T) { FT *f = (FT*)h; Ps d; d.f = f; d.c = c; atomic_store(&d.k, 0); atomic_store(&d.s, 0); pthread_t th[1024]; if (T > 1024) T = 1024; for (size_t i = 0; i < T; i++) if (pthread_create(&th[i], 0, psrun, &d)) die("no thread"); for (size_t i = 0; i < T; i++) pthread_join(th[i], 0); u64 s = d.s;
  for (size_t q = 0; q < atomic_load(&f->nlp); q++) { char *a = f->lp[q], *e = a + UNIT(f) * PIECE; for (int t = 0; t < f->T; t++) if (f->ar[t].e == e) e = f->ar[t].p; for (; a < e; a += UNIT(f)) { u64 *w = (u64*)a; if ((scr(w[7]) & (f->K - 1)) == c) for (int j = 0; j < 8; j++) s += mx(mx((u64)(w + j)) ^ w[j]); } } return s; }
// FASTCHECK_STAGES (a load in two stages, see fmap.c). At the end of the first stage: a copy of all entries of library names (some ten MB)
LEAN_EXPORT size_t ft_stageend(size_t h) { FT *f = (FT*)h; if (f->old || f->K < 2) die("stage"); size_t n = atomic_load(&f->nlp); f->old = calloc(n + 1, sizeof *f->old); if (!f->old) die("no memory"); for (size_t q = 0; q < n; q++) { char *a = f->lp[q], *e = a + UNIT(f) * PIECE; for (int t = 0; t < f->T; t++) if (f->ar[t].e == e) e = f->ar[t].p; f->old[q].a = a; f->old[q].e = e; if (!(f->old[q].copy = malloc(e - a + 1))) die("no memory"); memcpy(f->old[q].copy, a, e - a); } f->nold = n; return n; }
// the library entries of the first stage in part c that hold another key and constant than at its end; one that differs in anything else ends the run
LEAN_EXPORT size_t ft_libdiff(size_t h, size_t c) { FT *f = (FT*)h; size_t s = 0; for (size_t q = 0; q < f->nold; q++) for (char *a = f->old[q].a, *k = f->old[q].copy; a < f->old[q].e; a += UNIT(f), k += UNIT(f)) { const u64 *w = (const u64*)a, *o = (const u64*)k; if ((scr(o[7]) & (f->K - 1)) != c || !memcmp(w, o, 64)) continue; if (w[0] != o[0] || memcmp(w + 3, o + 3, 40)) die("a library entry of the first stage was changed"); s++; } return s; }
// microseconds of processor time of the calling thread (for the price of a replay of every module; changes nothing that is checked)
#include <time.h>
LEAN_EXPORT size_t ft_cputime(size_t z) { (void)z; struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return (size_t)t.tv_sec * 1000000 + (size_t)t.tv_nsec / 1000; }
