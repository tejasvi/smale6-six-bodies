/* kern1.c: the tests rgN, szN, t1N, t2N, t2vN of K40S.Ev2C (planner of cell 40) with unpacked polynomials; same answers as the compiled Lean functions.
   -DCMP: every call also runs the Lean function (orig_*) and compares. */
#include "base.h"
#include "consts.inc"
#include "scalars.inc"
#include "chains.inc"
#include "fields.inc"
/* ---- Lean numbers ---- */
typedef struct { lean_object h; int al, sz; const u64 *p; } mpzo;
static inline const u64 *limbs(b_lean_obj_arg o, int *n, u64 *t) { if (lean_is_scalar(o)) { *t = lean_unbox(o); *n = 1; return t; } const mpzo *z = (const mpzo *)o; *n = z->sz < 0 ? -z->sz : z->sz; return z->p; }
static u64 low64(b_lean_obj_arg o) { int n; u64 t; const u64 *p = limbs(o, &n, &t); return n ? p[0] : 0; }
static u128 low128(b_lean_obj_arg o) { int n; u64 t; const u64 *p = limbs(o, &n, &t); return n ? (u128)p[0] | (n > 1 ? (u128)p[1] << 64 : 0) : 0; }
static N toN(b_lean_obj_arg o) { int n; u64 t; const u64 *p = limbs(o, &n, &t); N r; r.n = n > 32 ? 32 : n; for (int i = 0; i < r.n; i++) r.l[i] = p[i]; r.nm(); return r; }
static inline u128 dig80(const u64 *p, int n, int s) { int o = 80 * s, l = o >> 6, h = o & 63; u64 a = l < n ? p[l] : 0, b = l + 1 < n ? p[l + 1] : 0; u128 v = ((u128)b << 64 | a) >> h; if (h > 48) v |= (u128)(l + 2 < n ? p[l + 2] : 0) << (128 - h); return v & (((u128)1 << 80) - 1); }
static void unP(P *o, b_lean_obj_arg x) {
  int n; u64 t; const u64 *p = limbs(x, &n, &t); int cy = 0, q = 0;
  for (int s = 0; s < 130; s++) { u128 d = dig80(p, n, s) + cy; i128 c; if (d >> 79) { c = (i128)d - ((i128)1 << 80); cy = 1; } else { c = (i128)d; cy = 0; } if (q < KN && POS[q] == s) o->c[q++] = (i64)c; }
}
static void unM(M *o, b_lean_obj_arg x) { int n; u64 t; const u64 *p = limbs(x, &n, &t); for (int s = 0; s < 4; s++) o->d[s] = dig80(p, n, s); u128 v = 0; if (n > 5) v = p[5]; if (n > 6) v |= (u128)p[6] << 64; o->d[4] = sat(v); if (n > 7) for (int i = 7; i < n; i++) if (p[i]) o->d[4] = ((u128)1 << SATB) - 1; }
static lean_obj_res mkN(const N &v) { if (!v.n) return lean_unsigned_to_nat(0); int k = v.n - 1; lean_object *r = lean_uint64_to_nat(v.l[k]); while (--k >= 0) { lean_object *s = lean_unsigned_to_nat(64), *a = lean_nat_shiftl(r, s); lean_dec(r); lean_object *b = lean_uint64_to_nat(v.l[k]); r = lean_nat_lor(a, b); lean_dec(a); lean_dec(b); } return r; }
static lean_obj_res pr(lean_obj_arg a, lean_obj_arg b) { lean_object *r = lean_alloc_ctor(0, 2, 0); lean_ctor_set(r, 0, a); lean_ctor_set(r, 1, b); return r; }
/* ---- caches of the mass records: recognised by the pointers and the lowest and highest limbs of their numbers ---- */
#define CB 64
typedef struct { const void *p[80]; u64 l[80], h[80]; int n; } Key;
static void key(Key *k, b_lean_obj_arg o, const unsigned char *fi, int n) { k->n = n; for (int i = 0; i < n; i++) { b_lean_obj_arg x = lean_ctor_get(o, fi[i]); int m; u64 t; const u64 *p = limbs(x, &m, &t); k->p[i] = lean_is_scalar(x) ? 0 : (const void *)x; k->l[i] = m ? p[0] : 0; k->h[i] = m ? p[m - 1] ^ ((u64)m << 1) ^ p[m / 2] : 0; } }
static int keq(const Key *a, const Key *b) { return a->n == b->n && !memcmp(a->p, b->p, sizeof(void *) * a->n) && !memcmp(a->l, b->l, 8 * a->n) && !memcmp(a->h, b->h, 8 * a->n); }
static struct { Key k; MB1 v; } C1[CB]; static int n1, i1; static struct { Key k; MB2 v; } C2[CB]; static int n2, i2;
static int lv = -1;
static MB1 *getB1(b_lean_obj_arg o) {
  Key k; key(&k, o, F1P, 24); int e = -1; for (int i = 0; i < n1; i++) { int q = (i1 + i) % CB; if (q < n1 && keq(&C1[q].k, &k)) { e = q; break; } }
  if (e < 0) { e = n1 < CB ? n1++ : (i1 + 1) % CB; C1[e].k = k; setB1(&C1[e].v, o); lv = -1; } i1 = e; MB1 *b = &C1[e].v; b->lc1 = low64(lean_ctor_get(o, 24)); b->lc2 = low64(lean_ctor_get(o, 25)); b->ys = low64(lean_ctor_get(o, 26)); b->kc1 = low64(lean_ctor_get(o, 27)); b->kc2 = low64(lean_ctor_get(o, 28)); b->dk = low64(lean_ctor_get(o, 29)); return b;
}
static MB2 *getB2(b_lean_obj_arg o) { Key k; key(&k, o, F2P, NF2P); int e = -1; for (int i = 0; i < n2; i++) { int q = (i2 + i) % CB; if (q < n2 && keq(&C2[q].k, &k)) { e = q; break; } } if (e < 0) { e = n2 < CB ? n2++ : (i2 + 1) % CB; C2[e].k = k; setB2(&C2[e].v, o); lv = -1; } i2 = e; return &C2[e].v; }
/* ---- the state of the square under test ---- */
static T1S S; static int zdone, t2lv; static u64 ka, kb, km; static u128 kold; static const MB1 *kB; static u64 kl[6]; static u64 ser = 1; static V2S V[3];
static u64 NC[8];
static void load(b_lean_obj_arg t) {
  init_pairs(); const MB1 *B = getB1(lean_ctor_get(t, 0)); u64 a = low64(lean_ctor_get(t, 1)), b = low64(lean_ctor_get(t, 2)), m = low64(lean_ctor_get(t, 3)); u128 o = low128(lean_ctor_get(t, 4)); int n; u64 q; const u64 *p = limbs(lean_ctor_get(t, 4), &n, &q); u64 o2 = n > 2 ? p[2] : 0; u64 l[6] = {B->lc1, B->lc2, B->ys, B->kc1, B->kc2, o2 ^ (B->dk << 40)};
  if (lv >= 0 && a == ka && b == kb && m == km && o == kold && B == kB && !memcmp(l, kl, sizeof l)) return;
  lv = 0; zdone = 0; t2lv = 0; ser++; ka = a; kb = b; km = m; kold = o; kB = B; memcpy(kl, l, sizeof l); S.B = B; S.C = 0; unP(&S.ua, lean_ctor_get(t, 1)); unP(&S.ub, lean_ctor_get(t, 2)); unM(&S.um, lean_ctor_get(t, 3)); S.oldN = toN(lean_ctor_get(t, 4)); st_rg(&S); lv = 1; NC[0]++;
}
static void ck_(void) { if (lv < 2) { st_ck(&S); lv = 2; NC[1]++; } }
static void t1_(void) { ck_(); if (lv < 3) { st_t1(&S); lv = 3; NC[2]++; } }
static int f_rg(b_lean_obj_arg t) { load(t); return S.r.rg; }
static int f_sz(b_lean_obj_arg t) {
  load(t); ck_(); if (!S.r.ck0) return 0; int p = S.r.ckp, q = S.r.ckq, j = S.r.ckj; if (p + q + j == 2) { t1_(); if (!(t2lv & 8)) { st_szc(&S); t2lv |= 8; } } else return 0;
  if (!p && q && j) { st_mp1(&S); st_mp(&S); return S.z.mp; } if (p && !q && j) { st_mq1(&S); st_mq(&S); return S.z.mq; } if (p && q && !j) { st_mj1(&S); st_mj(&S); return S.z.mj; } return 0;
}
static lean_obj_res f_t1(b_lean_obj_arg t) {
  load(t); ck_(); int all = S.r.ck0 && S.r.ckp && S.r.ckq && S.r.ckj; if (all) t1_();
  lean_object *z = lean_box(0); if (!all) return pr(lean_box(S.r.ck0), pr(lean_box(S.r.ckp), pr(lean_box(S.r.ckq), pr(lean_box(S.r.ckj), pr(z, pr(lean_box(0), pr(z, pr(z, pr(z, z)))))))));     /* the other numbers are not used then */
  return pr(lean_box(1), pr(lean_box(1), pr(lean_box(1), pr(lean_box(1), pr(mkN(S.r.st), pr(lean_box(S.r.ck), pr(mkN(S.r.dd), pr(mkN(S.r.Ep), pr(mkN(S.r.Eq), mkN(S.r.Ej))))))))));
}
static int t2f(int q) { static const int bit[3] = {1, 2, 4}; if (!(t2lv & bit[q])) { if (q == 0) { st_cvp1(&S); st_cvp(&S); } else if (q == 1) { st_cvq1(&S); st_cvq(&S); } else { st_cvj1(&S); st_cvj(&S); } t2lv |= bit[q]; } return q == 0 ? S.s.cvp : q == 1 ? S.s.cvq : S.s.cvj; }
/* ---- the exported functions ---- */
#ifdef CMP
extern "C" { uint8_t orig_rgN(lean_object *); uint8_t orig_szN(lean_object *); lean_object *orig_t1N(lean_object *); lean_object *orig_t2N(lean_object *); lean_object *orig_t2vN(lean_object *); }
static u64 CN[8], CE[8]; static lean_object *OI[3];
static void rep(int k, int bad, const char *w) { CN[k]++; if (bad) { CE[k]++; if (CE[k] <= 12) fprintf(stderr, "CMP %s differs (call %llu)\n", w, (unsigned long long)CN[k]); } }
__attribute__((destructor)) static void cend(void) { fprintf(stderr, "CMP calls rg %llu sz %llu t1 %llu t2 %llu t2v %llu | different %llu %llu %llu %llu %llu\n", (unsigned long long)CN[0], (unsigned long long)CN[1], (unsigned long long)CN[2], (unsigned long long)CN[3], (unsigned long long)CN[4], (unsigned long long)CE[0], (unsigned long long)CE[1], (unsigned long long)CE[2], (unsigned long long)CE[3], (unsigned long long)CE[4]); }
static void dnat(FILE *f, const char *n, int i, b_lean_obj_arg o) { int m; u64 t; const u64 *p = limbs(o, &m, &t); fprintf(f, "%s %d ", n, i); if (!m) fputc('0', f); for (int k = m - 1; k >= 0; k--) fprintf(f, k == m - 1 ? "%llx" : "%016llx", (unsigned long long)p[k]); fputc('\n', f); }
static void dmpin(FILE *f, b_lean_obj_arg t) { b_lean_obj_arg B = lean_ctor_get(t, 0); for (int i = 0; i < 30; i++) dnat(f, "MB1", i, lean_ctor_get(B, i)); for (int i = 1; i < 5; i++) dnat(f, "T1I", i, lean_ctor_get(t, i)); }
static int nd1, nd2;
static b_lean_obj_res at(b_lean_obj_arg o, int k) { while (k--) o = lean_ctor_get(o, 1); return o; }
#endif
extern "C" LEAN_EXPORT uint8_t l_K40S_Ev2C_rgN(lean_object *t) { int r = f_rg(t);
#ifdef CMP
  rep(0, r != orig_rgN(t), "rgN");
#endif
  return r; }
extern "C" LEAN_EXPORT uint8_t l_K40S_Ev2C_szN(lean_object *t) { int r = f_sz(t);
#ifdef CMP
  rep(1, r != orig_szN(t), "szN");
#endif
  return r; }
extern "C" LEAN_EXPORT lean_object *l_K40S_Ev2C_t1N(lean_object *t) { lean_object *r = f_t1(t);
#ifdef CMP
  lean_object *o = orig_t1N(t); int bad = 0; for (int k = 0; k < 4; k++) bad |= lean_unbox(lean_ctor_get(at(r, k), 0)) != lean_unbox(lean_ctor_get(at(o, k), 0)); if (!bad && S.r.ck0 && S.r.ckp && S.r.ckq && S.r.ckj) { for (int k = 4; k < 9; k++) { b_lean_obj_arg a = lean_ctor_get(at(r, k), 0), b = lean_ctor_get(at(o, k), 0); if (toN(a) != toN(b)) { bad = 1; fprintf(stderr, "CMP t1 field %d\n", k); } } if (toN(lean_ctor_get(at(r, 8), 1)) != toN(lean_ctor_get(at(o, 8), 1))) bad = 1; } lean_dec(o); if (bad && nd1++ < 1) { FILE *f = fopen("dump_t1.txt", "w"); dmpin(f, t); dump_R1(f, &S); fclose(f); } rep(2, bad, "t1N");
#endif
  return r; }
extern "C" LEAN_EXPORT lean_object *l_K40S_Ev2C_t2N(lean_object *x) {
  lean_object *t = lean_ctor_get(x, 0); load(t); S.C = getB2(lean_ctor_get(x, 1)); t1_(); int f[3]; for (int q = 0; q < 3; q++) f[q] = t2f(q); lean_object *ip[3]; for (int q = 0; q < 3; q++) { lean_inc(x); ip[q] = lean_alloc_ctor(0, 1, 16); lean_ctor_set(ip[q], 0, x); lean_ctor_set_uint64(ip[q], 8, (u64)q); lean_ctor_set_uint64(ip[q], 16, ser); }
#ifdef CMP
  lean_inc(x); lean_object *o = orig_t2N(x); int bad = 0; for (int k = 0; k < 3; k++) bad |= f[k] != (int)lean_unbox(lean_ctor_get(at(o, k), 0)); for (int k = 0; k < 3; k++) { if (OI[k]) lean_dec(OI[k]); OI[k] = k < 2 ? lean_ctor_get(at(o, 3 + k), 0) : lean_ctor_get(at(o, 4), 1); lean_inc(OI[k]); } lean_dec(o); if (bad && nd2++ < 1) { FILE *f = fopen("dump_t2.txt", "w"); dmpin(f, t); b_lean_obj_arg cc = lean_ctor_get(x, 1); for (int i = 0; i < (int)lean_ctor_num_objs(cc); i++) dnat(f, "MB2", i, lean_ctor_get(cc, i)); dump_R1(f, &S); dump_R2(f, &S); fclose(f); } rep(3, bad, "t2N");
#endif
  lean_dec(x); return pr(lean_box(f[0]), pr(lean_box(f[1]), pr(lean_box(f[2]), pr(ip[0], pr(ip[1], ip[2])))));
}
extern "C" LEAN_EXPORT lean_object *l_K40S_Ev2C_t2vN(lean_object *i) {
  int q = (int)lean_ctor_get_uint64(i, 8); if (lean_ctor_get_uint64(i, 16) != ser) { lean_object *x = lean_ctor_get(i, 0); load(lean_ctor_get(x, 0)); S.C = getB2(lean_ctor_get(x, 1)); t1_(); }
  t2f(0); t2f(1); t2f(2); if (!(t2lv & 16)) { st_t2c(&S); t2lv |= 16; } if (q == 0) { st_inpp1(&S); st_inpp(&S, &V[0]); } else if (q == 1) { st_inpq1(&S); st_inpq(&S, &V[1]); } else { st_inpj1(&S); st_inpj(&S, &V[2]); } st_t2v(&V[q]); RV *r = &V[q].r;
#ifdef CMP
  lean_object *o = orig_t2vN(OI[q]); int d = (int)lean_unbox(lean_ctor_get(o, 0)), kp = (int)lean_unbox(lean_ctor_get(lean_ctor_get(o, 1), 0)), kmm = (int)lean_unbox(lean_ctor_get(lean_ctor_get(o, 1), 1)); lean_dec(o); int bad = d != r->ckD || (d && (kp != r->kP || kmm != r->kM)); static int nd3; if (bad && nd3++ < 1) { FILE *f = fopen("dump_t3.txt", "w"); fprintf(f, "WHICH B %d\n", q); for (int k = 0; k < (int)lean_ctor_num_objs(OI[q]); k++) dnat(f, "V2I", k, lean_ctor_get(OI[q], k)); dump_RV(f, &V[q]); fclose(f); } rep(4, bad, "t2vN");
#endif
  return pr(lean_box(r->ckD), pr(lean_box(r->kP), lean_box(r->kM)));
}
extern "C" LEAN_EXPORT lean_object *l_K40S_Ev2C_vk(uint8_t cv, lean_object *i) {                            /* (cv && cD, kP, kM); without cv nothing is used */
#ifndef CMP
  if (!cv) return pr(lean_box(0), pr(lean_box(0), lean_box(0)));
#endif
  lean_object *r = l_K40S_Ev2C_t2vN(i); if (cv) return r; lean_object *s = lean_ctor_get(r, 1); lean_inc(s); lean_dec(r); return pr(lean_box(0), s);
}
