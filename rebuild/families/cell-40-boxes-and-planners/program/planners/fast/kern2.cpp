/* kern2.cpp: the register operations K40W.Flt.* (FltV1 .. V3, FilV1, FilV4, FilV6, CubCstV3) and K40G.addG / subG of the planner of cell 40 with unpacked coefficients, same results;
   included behind kern1.cpp.  A register handed back to Lean is a normal FR object (a, b, m, q as packed numbers) that carries its unpacked form behind the four fields; it is used only while the
   fields are the ones it was made with (pointers and lowest limbs), otherwise the fields are unpacked again.  -DCMP: every call also runs the Lean function (orig_*) and compares. */
typedef struct { int al, sz; const u64 *p; } mpz1;
extern "C" lean_object *lean_alloc_mpz(mpz1 *);                                                              /* copies the number (runtime, GMP build) */
#define QF(n) l_K40W_Flt_##n
struct FU { P a, b; u64 m[5]; int q; };
struct FX { u64 mg; const void *f[4]; u64 l0, l1; FU u; };
static const u64 MGK = 0x7a3f51c2d90b64e7ull;
#define FXS ((unsigned)sizeof(FX))
static const unsigned FXT = (unsigned)((sizeof(lean_object) + 32 + sizeof(FX) + 7) & ~7ull);
static u64 mc(u128 x) { return x >> 62 ? 1ull << 62 : (u64)x; }
static void unFf(FU &u, b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg m, u64 q) { unP(&u.a, a); unP(&u.b, b); M t; unM(&t, m); for (int i = 0; i < 5; i++) u.m[i] = mc(t.d[i]); u.q = q > 100000 ? 100000 : (int)q; }
static inline FX *fx(b_lean_obj_arg o) { return (FX *)((char *)lean_ctor_obj_cptr((lean_object *)o) + 32); }
static const FU &G(b_lean_obj_arg o, FU &t) {
  if (o->m_cs_sz == FXT && lean_ctor_num_objs((lean_object *)o) == 4) { FX *x = fx(o); if (x->mg == MGK && x->f[0] == lean_ctor_get(o, 0) && x->f[1] == lean_ctor_get(o, 1) && x->f[2] == lean_ctor_get(o, 2) && x->f[3] == lean_ctor_get(o, 3) && x->l0 == low64(lean_ctor_get(o, 0)) && x->l1 == low64(lean_ctor_get(o, 1))) return x->u; }
  unFf(t, lean_ctor_get(o, 0), lean_ctor_get(o, 1), lean_ctor_get(o, 2), low64(lean_ctor_get(o, 3))); return t;
}
static lean_obj_res mkL(const u64 *l, int n) { while (n && !l[n - 1]) n--; if (!n) return lean_box(0); if (n == 1 && l[0] <= LEAN_MAX_SMALL_NAT) return lean_box(l[0]); mpz1 w; w.al = n; w.sz = n; w.p = l; return lean_alloc_mpz(&w); }
static lean_obj_res pkP(const P &p) {                                                                      /* sum c_i 2^(80 pos_i) mod 2^10400 */
  u64 l[164]; memset(l, 0, sizeof l); i64 cy = 0; int q = 0;
  for (int s = 0; s < 130; s++) { i128 v = cy; if (q < KN && POS[q] == s) v += p.c[q++]; u128 d = (u128)v & (((u128)1 << 80) - 1); cy = (i64)((v - (i128)d) >> 80); if (!d) continue; int o = 80 * s, w = o >> 6, h = o & 63; l[w] |= (u64)(d << h); if (h) { l[w + 1] |= (u64)((d << h) >> 64); if (h > 48) l[w + 2] |= (u64)(d >> (128 - h)); } else l[w + 1] |= (u64)(d >> 64); }
  l[162] &= 0xffffffffull; l[163] = 0; return mkL(l, 163);
}
static lean_obj_res pkM(const u64 *m) { u64 l[8]; memset(l, 0, sizeof l); u128 cy = 0; for (int s = 0; s < 5; s++) { u128 v = cy + m[s]; u128 d = s < 4 ? v & (((u128)1 << 80) - 1) : v; cy = s < 4 ? v >> 80 : 0; int o = 80 * s, w = o >> 6, h = o & 63; l[w] |= (u64)(d << h); l[w + 1] |= h ? (u64)((d << h) >> 64) : (u64)(d >> 64); if (h > 48) l[w + 2] |= (u64)(d >> (128 - h)); } return mkL(l, 8); }
static lean_obj_res pkF(const FU &u) {
  lean_object *o = lean_alloc_ctor(0, 4, FXS), *a = pkP(u.a), *b = pkP(u.b), *m = pkM(u.m), *q = lean_box((size_t)u.q); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); lean_ctor_set(o, 2, m); lean_ctor_set(o, 3, q);
  FX *x = fx(o); x->mg = MGK; x->f[0] = a; x->f[1] = b; x->f[2] = m; x->f[3] = q; x->l0 = low64(a); x->l1 = low64(b); x->u = u; return o;
}
/* ---- the operations on unpacked registers; false = none ---- */
#define V33 33
static inline bool okm(const u64 *m) { return ((m[0] | m[1] | m[2] | m[3] | m[4]) >> V33) == 0; }
static inline u64 smm(const u64 *m) { return m[0] + m[1] + m[2] + m[3] + m[4]; }
static inline int upE(u64 t) { int e = 0; if (!(t >= 65536)) e += 16, t <<= 16; if (!(t >= 16777216)) e += 8, t <<= 8; if (!(t >= 268435456)) e += 4, t <<= 4; if (!(t >= 1073741824)) e += 2, t <<= 2; if (!(t >= 2147483648ull)) e += 1; return e; }
static inline int dnE(u64 t) { return t <= 0x1ffffffffull ? 1 : t <= 0x3ffffffffull ? 2 : t <= 0x7ffffffffull ? 3 : 4; }
static bool dnU(FU &o, const FU &x, u64 d) {
  if (d > 32 || d > (u64)x.q) return false; int s = (int)d; EACH { o.a.c[i] = (i64)((((i128)x.a.c[i] << (32 - s)) + ((i128)1 << 31)) >> 32); o.b.c[i] = (i64)((((i128)x.b.c[i] << (32 - s)) + ((i128)1 << 31)) >> 32); }
  for (int i = 0; i < 5; i++) o.m[i] = mc((((u128)x.m[i] << (32 - s)) + RDM32) >> 32); o.q = x.q - s; return okm(o.m);
}
static void sizes(u64 *r, const P &a, const P &b, u64 m4) { u128 s[4] = {0, 0, 0, 0}; EACH s[DEG[i]] += mxs(aoff(a.c[i]), aoff(b.c[i])); for (int k = 0; k < 4; k++) r[k] = mc((s[k] + 0x33f) >> 4); r[4] = mc((u128)51 + m4); }
static bool finU(FU &o, const P &a, const P &b, u64 m4, int q) {
  u64 m[5]; sizes(m, a, b, m4); if (!okm(m)) return false; u64 L = smm(m);
  if (L <= 0xffffffffull) { int e = upE(L); for (int i = 0; i < 5; i++) o.m[i] = m[i] << e; if (!okm(o.m)) return false; EACH { o.a.c[i] = a.c[i] << e; o.b.c[i] = b.c[i] << e; } o.q = q + e; return true; }
  FU t; t.a = a; t.b = b; memcpy(t.m, m, sizeof m); t.q = q; return dnU(o, t, dnE(L));
}
static void cprod(W *re, W *im, const FU &x, const FU &y) {                                                  /* the complex product, cut to the kept slots */
  memset(re, 0, sizeof *re); memset(im, 0, sizeof *im);
  for (int i = 0; i < KN; i++) { i64 a = x.a.c[i], b = x.b.c[i]; if (!(a | b)) continue; const PR *p = &PRS[i]; for (int q = 0; q < p->n; q++) { int j = p->j[q], k = p->k[q]; i64 c = y.a.c[j], d = y.b.c[j]; re->c[k] += (i128)a * c - (i128)b * d; im->c[k] += (i128)a * d + (i128)b * c; } }
}
static bool mulU(FU &o, const FU &x, const FU &y) {
  if (x.q + y.q < 32) return false; W re, im; cprod(&re, &im, x, y); FU t; EACH { t.a.c[i] = (i64)((re.c[i] + ((i128)1 << 31)) >> 32); t.b.c[i] = (i64)((im.c[i] + ((i128)1 << 31)) >> 32); }
  u128 z[5] = {0, 0, 0, 0, 0}; for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) z[i + j < 4 ? i + j : 4] += (u128)(x.m[i] >> 60 ? 1ull << 60 : x.m[i]) * (y.m[j] >> 60 ? 1ull << 60 : y.m[j]); for (int i = 0; i < 5; i++) t.m[i] = mc((z[i] + RDM32) >> 32);
  t.q = x.q + y.q - 32; u64 L = smm(t.m); if (0x10000000ull <= L && L <= 0xffffffffull && okm(t.m)) { o = t; return true; } return finU(o, t.a, t.b, t.m[4], t.q);
}
static bool addU(FU &o, const FU &x0, const FU &y0, int sg) {
  FU t; const FU *x = &x0, *y = &y0; if (x->q < y->q) { if (!dnU(t, *y, (u64)(y->q - x->q))) return false; y = &t; } else if (y->q < x->q) { if (!dnU(t, *x, (u64)(x->q - y->q))) return false; x = &t; }
  P a, b; if (sg > 0) EACH { a.c[i] = x->a.c[i] + y->a.c[i]; b.c[i] = x->b.c[i] + y->b.c[i]; } else EACH { a.c[i] = x->a.c[i] - y->a.c[i]; b.c[i] = x->b.c[i] - y->b.c[i]; }
  return finU(o, a, b, mc((u128)x->m[4] + y->m[4]), x->q);
}
static void cz0(FU &o, i64 a, i64 b, u64 m, int q) { memset(&o, 0, sizeof o); o.a.c[0] = a; o.b.c[0] = b; o.m[0] = m; o.q = q; }
static void natU(FU &o, u64 n, int e) { cz0(o, (i64)(n << e), 0, n << e, e); }
static bool cstU(FU &o, const N &a1, const N &a2, const N &b1, const N &b2, int q) { N n = (a1 + a2) + (b1 + b2); if (N(0xffffffffull) < n) return false; u64 t = (u64)n; int e = upE(t); if (t << e >> V33) return false; cz0(o, ((i64)(u64)a1 << e) - ((i64)(u64)a2 << e), ((i64)(u64)b1 << e) - ((i64)(u64)b2 << e), t << e, q + e); return true; }
static bool slkU(FU &o, const FU &x, const N &t) { if (N(0x7fffffffffffffffull) < t) return false; return finU(o, x.a, x.b, mc((u128)x.m[4] + (u64)t), x.q); }
static N rem4(u64 E, int qe, int qp) { N e(E), e2 = e * e; return ndiv(N(4) * ((e2 * e2) * (N(1) << qp)), N(3) * (N(1) << (4 * qe))) + N(1); }
static const FU &ONE() { static FU o; static bool d; if (!d) { natU(o, 1, 31); d = true; } return o; }
static inline bool quart(u64 E, int q) { return q >= 64 ? true : ((u128)E * 4) <= ((u128)1 << q); }
static bool pinvU(FU &o, const FU &e) { u64 E = smm(e.m); if (!quart(E, e.q)) return false; FU a, b, c, d, f; return addU(a, ONE(), e, -1) && mulU(b, e, a) && addU(c, ONE(), b, -1) && mulU(d, e, c) && addU(f, ONE(), d, -1) && slkU(o, f, rem4(E, e.q, f.q)); }
static const i64 OFF = 549755813888ll;
static bool lamIU(FU &o, const FU &x) {
  if (x.q > 58) return false; i64 ca = (i64)((u64)(x.a.c[0] + OFF) & 1099511627775ull) - OFF, cb = (i64)((u64)(x.b.c[0] + OFF) & 1099511627775ull) - OFF; u128 D = (u128)((i128)ca * ca) + (u128)((i128)cb * cb);
  auto d = [&](i64 v) -> N { if (v <= 0) return N(); return ndiv(N((u128)(u64)v << 58), N(D)); }; return cstU(o, d(ca), d(-ca), d(-cb), d(cb), 58 - x.q);
}
static bool invU(FU &o, const FU &x) { FU l, g, e, u; return lamIU(l, x) && mulU(g, l, x) && addU(e, g, ONE(), -1) && pinvU(u, e) && mulU(o, l, u); }
/* the inverse square root */
static N sqtN(const N &n) {                                                                                 /* FltV3.sqt: six steps from the start hlf n, word by word */
  N m = n; int t[5] = {64, 32, 16, 8, 4}, e = 0; for (int i = 0; i < 5; i++) { N k = i == 0 ? N(1) << 64 : N((u64)1 << t[i]); if (k <= m) { e += t[i]; m = m >> t[i]; } }
  N x = N(1) << ((e >> 1) + 2); for (int i = 0; i < 6; i++) x = (x + ndiv(n, x)) >> 1; return x;
}
static bool lamSU(FU &o, const FU &x) {
  int s = 32 + (x.q & 1); i64 ca = (i64)((u64)(x.a.c[0] + OFF) & 1099511627775ull) - OFF, cb = (i64)((u64)(x.b.c[0] + OFF) & 1099511627775ull) - OFF; N D((u128)((i128)ca * ca) + (u128)((i128)cb * cb));
  N R = sqtN(D << (2 * s)), pa = ca > 0 ? N((u64)ca) << s : N(), na = ca < 0 ? N((u64)-ca) << s : N(), U = sqtN(nsub(R + pa, na) >> 1), V = sqtN(nsub(R + na, pa) >> 1);
  N L1 = ndiv(U << 59, R), L2 = ndiv(V << 59, R); int h = (x.q + 1) >> 1; if (h > 43) return false; return cb >= 0 ? cstU(o, L1, N(), N(), L2, 43 - h) : cstU(o, L1, N(), L2, N(), 43 - h);
}
static bool pisqU(FU &o, const FU &e) { u64 E = smm(e.m); if (!quart(E, e.q)) return false; FU n5, n6, n8, a1, a2, a3, a4, a5, p; natU(n5, 5, 29); natU(n6, 6, 29); natU(n8, 8, 28); if (!(mulU(a1, n5, e) && addU(a2, n6, a1, -1) && mulU(a3, e, a2) && addU(a4, n8, a3, -1) && mulU(a5, e, a4))) return false; a5.q += 4; return addU(p, ONE(), a5, -1) && slkU(o, p, rem4(E, e.q, p.q)); }
static bool isqU(FU &o, const FU &x) { FU l, l2, g, e, u; return lamSU(l, x) && mulU(l2, l, l) && mulU(g, l2, x) && addU(e, g, ONE(), -1) && pisqU(u, e) && mulU(o, l, u); }
static int nzU(const FU &x) { FU l, g, e; if (!(lamIU(l, x) && mulU(g, l, x) && addU(e, g, ONE(), -1))) return -1; u64 E = smm(e.m); return e.q >= 64 ? 1 : (u128)E < ((u128)1 << e.q); }
static bool nrU(FU &o, const P &a, const P &b, const M &m) {
  u128 w = 0; for (int i = 0; i < 5; i++) w |= m.d[i]; if (w >> V33) return false; EACH { o.a.c[i] = (i64)((((i128)a.c[i] << 31) + ((i128)1 << 35)) >> 36); o.b.c[i] = (i64)((((i128)b.c[i] << 31) + ((i128)1 << 35)) >> 36); } for (int i = 0; i < 5; i++) o.m[i] = mc(((m.d[i] << 31) + RDM36) >> 36); o.q = 27; return okm(o.m);
}
static bool letU(FU &o, const P &a, const P &b, const M &m, const N &c1, const N &c2, const FU &l) { FU r, c, t; const N H(0x20000000000ull); return nrU(r, a, b, m) && cstU(c, nsub(c1, H), nsub(H, c1), nsub(c2, H), nsub(H, c2), 24) && mulU(t, c, r) && mulU(o, l, t); }
/* the sign tests */
static void rsz(const FU &x, bool im, u128 &s, u128 &v0) { u128 t = 0; for (int i = 1; i < KN; i++) { u128 a = aoff(x.a.c[i]), b = aoff(x.b.c[i]); t += ISR[i] ? 16 * (im ? b : a) : mxs(a, b); } s = t + (u128)16 * x.m[4] + 805; v0 = im ? aoff(x.b.c[0]) : aoff(x.a.c[0]); }
static int imU(const FU &x) { u128 s, v; rsz(x, true, s, v); return s + 1 <= 16 * v; }
static i128 uvr(const FU &x) { u128 s, v; rsz(x, false, s, v); return (i128)16 * x.a.c[0] + (i128)s; }          /* uVr minus 16 * 2^79 */
static int ngU(const FU &x) { return uvr(x) <= 0; }
static N pos(i128 v) { return v > 0 ? N((u128)v) : N(); }
static int hoU(const N &S0, const N &K0, const N &K1, const N &M0, const N &M1, const N &P0, const FU &x, const FU &z) { if (x.q > 68 || z.q > 128) return 0; u128 s, v; rsz(x, false, s, v); return s_hoB(S0, K0, K1, M0, M1, P0, nsub(N(16) * N(v), N(s)) << (68 - x.q), (N(16) * (N(v) + N(1)) + N(s)) << (68 - x.q), pos(uvr(z)) << (128 - z.q)); }
static int bgU(const N &K1, const N &M1, const N &P0, const FU &x, const FU &z) { u128 s, v; rsz(x, false, s, v); N a = N(16) * (N(v) + N(1)) + N(s), w = pos(uvr(z)); int e = x.q + 4, h = z.q + 4; return ((((M1 * a + (K1 << e)) * (a * (a * a))) * w) << 60) < ((P0 * (P0 * P0)) << (20 + 4 * e + h)); }
/* ---- the functions Lean calls ---- */
static inline lean_obj_res ret(bool ok, const FU &u, lean_obj_arg k) { if (!ok) { lean_dec(k); return lean_box(0); } return lean_apply_1(k, pkF(u)); }
#ifdef CMP
#define FN2(X) X(mulF___redArg) X(addF___redArg) X(subF___redArg) X(finF___redArg) X(dnF___redArg) X(cstF___redArg) X(slkF___redArg) X(pinvF___redArg) X(invF___redArg) X(isqF___redArg) X(nzF___redArg) X(nrF___redArg) X(letR___redArg) X(ngF) X(imT) X(ngT) X(hoT) X(bgT)
enum { 
#define E_(n) K_##n,
FN2(E_) K_END };
static const char *NM2[] = {
#define S_(n) #n,
FN2(S_) "" };
extern "C" { lean_object *orig_mulF___redArg(lean_object *, lean_object *, lean_object *); lean_object *orig_addF___redArg(lean_object *, lean_object *, lean_object *); lean_object *orig_subF___redArg(lean_object *, lean_object *, lean_object *); lean_object *orig_finF___redArg(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
lean_object *orig_dnF___redArg(lean_object *, lean_object *, lean_object *); lean_object *orig_cstF___redArg(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *); lean_object *orig_slkF___redArg(lean_object *, lean_object *, lean_object *); lean_object *orig_pinvF___redArg(lean_object *, lean_object *);
lean_object *orig_invF___redArg(lean_object *, lean_object *); lean_object *orig_isqF___redArg(lean_object *, lean_object *); lean_object *orig_nzF___redArg(lean_object *, lean_object *); lean_object *orig_nrF___redArg(lean_object *, lean_object *, lean_object *, lean_object *);
lean_object *orig_letR___redArg(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *); lean_object *orig_ngF(lean_object *); uint8_t orig_imT(lean_object *); uint8_t orig_ngT(lean_object *); uint8_t orig_hoT(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *); uint8_t orig_bgT(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *); }
static u64 Q2[K_END + 1], E2[K_END + 1];
static lean_object *capf(lean_object *r) { lean_object *o = lean_alloc_ctor(1, 1, 0); lean_ctor_set(o, 0, r); return o; }
static lean_object *cap(void) { return lean_alloc_closure((void *)capf, 1, 0); }
static bool feq(const FU &u, b_lean_obj_arg o) { FU t; unFf(t, lean_ctor_get(o, 0), lean_ctor_get(o, 1), lean_ctor_get(o, 2), low64(lean_ctor_get(o, 3))); return !memcmp(&t.a, &u.a, sizeof(P)) && !memcmp(&t.b, &u.b, sizeof(P)) && !memcmp(t.m, u.m, sizeof t.m) && t.q == u.q; }
static void rep2(int k, bool bad) { Q2[k]++; if (bad && E2[k]++ < 4) fprintf(stderr, "CMP2 %s differs (call %llu)\n", NM2[k], (unsigned long long)Q2[k]); }
static void chkF(int k, bool ok, const FU &u, lean_obj_arg o) { bool bad = ok != !lean_is_scalar(o) || (ok && !feq(u, lean_ctor_get(o, 0))); if (bad && E2[k] < 2) { fprintf(stderr, "  mine %d lean %d", ok, !lean_is_scalar(o)); if (ok && !lean_is_scalar(o)) { FU t; b_lean_obj_arg r = lean_ctor_get(o, 0); unFf(t, lean_ctor_get(r, 0), lean_ctor_get(r, 1), lean_ctor_get(r, 2), low64(lean_ctor_get(r, 3))); fprintf(stderr, " q %d %d a0 %lld %lld b0 %lld %lld m %llx %llx %llx %llx %llx | %llx %llx %llx %llx %llx", u.q, t.q, (long long)u.a.c[0], (long long)t.a.c[0], (long long)u.b.c[0], (long long)t.b.c[0], (unsigned long long)u.m[0], (unsigned long long)u.m[1], (unsigned long long)u.m[2], (unsigned long long)u.m[3], (unsigned long long)u.m[4], (unsigned long long)t.m[0], (unsigned long long)t.m[1], (unsigned long long)t.m[2], (unsigned long long)t.m[3], (unsigned long long)t.m[4]); } fputc('\n', stderr); } lean_dec(o); rep2(k, bad); }
__attribute__((destructor)) static void cend2(void) { fprintf(stderr, "CMP2 calls"); for (int i = 0; i < K_END; i++) if (Q2[i]) fprintf(stderr, " %s %llu/%llu", NM2[i], (unsigned long long)E2[i], (unsigned long long)Q2[i]); fprintf(stderr, " (different/calls)\n"); }
#define CK(k, ok, u, o) chkF(K_##k, ok, u, o)
#define CB_(k, v, o) rep2(K_##k, (v) != (o))
#define INC(x) lean_inc(x)
#else
#define CK(k, ok, u, o)
#define CB_(k, v, o)
#define INC(x)
#endif
#define EXP extern "C" LEAN_EXPORT lean_object *
EXP l_K40W_Flt_mulF___redArg(lean_object *x, lean_object *y, lean_object *k) { init_pairs(); FU t1, t2, u; bool ok = mulU(u, G(x, t1), G(y, t2)); CK(mulF___redArg, ok, u, orig_mulF___redArg(x, y, cap())); return ret(ok, u, k); }
EXP l_K40W_Flt_addF___redArg(lean_object *x, lean_object *y, lean_object *k) { init_pairs(); FU t1, t2, u; bool ok = addU(u, G(x, t1), G(y, t2), 1); INC(x); INC(y); CK(addF___redArg, ok, u, orig_addF___redArg(x, y, cap())); lean_dec(x); lean_dec(y); return ret(ok, u, k); }
EXP l_K40W_Flt_subF___redArg(lean_object *x, lean_object *y, lean_object *k) { init_pairs(); FU t1, t2, u; bool ok = addU(u, G(x, t1), G(y, t2), -1); INC(x); INC(y); CK(subF___redArg, ok, u, orig_subF___redArg(x, y, cap())); lean_dec(x); lean_dec(y); return ret(ok, u, k); }
EXP l_K40W_Flt_finF___redArg(lean_object *a, lean_object *b, lean_object *m, lean_object *q, lean_object *k) { FU t, u; unFf(t, a, b, m, low64(q)); bool ok = finU(u, t.a, t.b, t.m[4], t.q); INC(q); CK(finF___redArg, ok, u, orig_finF___redArg(a, b, m, q, cap())); lean_dec(q); return ret(ok, u, k); }
EXP l_K40W_Flt_dnF___redArg(lean_object *x, lean_object *d, lean_object *k) { FU t, u; bool ok = dnU(u, G(x, t), low64(d)); INC(x); CK(dnF___redArg, ok, u, orig_dnF___redArg(x, d, cap())); lean_dec(x); return ret(ok, u, k); }
EXP l_K40W_Flt_cstF___redArg(lean_object *a1, lean_object *a2, lean_object *b1, lean_object *b2, lean_object *q, lean_object *k) { FU u; bool ok = cstU(u, toN(a1), toN(a2), toN(b1), toN(b2), (int)low64(q)); CK(cstF___redArg, ok, u, orig_cstF___redArg(a1, a2, b1, b2, q, cap())); return ret(ok, u, k); }
EXP l_K40W_Flt_slkF___redArg(lean_object *x, lean_object *t, lean_object *k) { FU w, u; bool ok = slkU(u, G(x, w), toN(t)); INC(x); CK(slkF___redArg, ok, u, orig_slkF___redArg(x, t, cap())); lean_dec(x); return ret(ok, u, k); }
EXP l_K40W_Flt_pinvF___redArg(lean_object *x, lean_object *k) { init_pairs(); FU w, u; bool ok = pinvU(u, G(x, w)); INC(x); CK(pinvF___redArg, ok, u, orig_pinvF___redArg(x, cap())); lean_dec(x); return ret(ok, u, k); }
EXP l_K40W_Flt_invF___redArg(lean_object *x, lean_object *k) { init_pairs(); FU w, u; bool ok = invU(u, G(x, w)); INC(x); CK(invF___redArg, ok, u, orig_invF___redArg(x, cap())); lean_dec(x); return ret(ok, u, k); }
EXP l_K40W_Flt_isqF___redArg(lean_object *x, lean_object *k) { init_pairs(); FU w, u; bool ok = isqU(u, G(x, w)); INC(x); CK(isqF___redArg, ok, u, orig_isqF___redArg(x, cap())); lean_dec(x); return ret(ok, u, k); }
EXP l_K40W_Flt_nzF___redArg(lean_object *x, lean_object *k) { init_pairs(); FU w; int r = nzU(G(x, w));
#ifdef CMP
  lean_inc(x); lean_object *o = orig_nzF___redArg(x, cap()); int z = lean_is_scalar(o) ? -1 : (int)lean_unbox(lean_ctor_get(o, 0)); lean_dec(o); CB_(nzF___redArg, r, z);
#endif
  lean_dec(x); if (r < 0) { lean_dec(k); return lean_box(0); } return lean_apply_1(k, lean_box((size_t)r)); }
EXP l_K40W_Flt_nrF___redArg(lean_object *a, lean_object *b, lean_object *m, lean_object *k) { P p, q; M z; FU u; unP(&p, a); unP(&q, b); unM(&z, m); bool ok = nrU(u, p, q, z); CK(nrF___redArg, ok, u, orig_nrF___redArg(a, b, m, cap())); return ret(ok, u, k); }
EXP l_K40W_Flt_letR___redArg(lean_object *a, lean_object *b, lean_object *m, lean_object *c1, lean_object *c2, lean_object *l, lean_object *k) { init_pairs(); P p, q; M z; FU w, u; unP(&p, a); unP(&q, b); unM(&z, m); bool ok = letU(u, p, q, z, toN(c1), toN(c2), G(l, w)); INC(c1); INC(c2); INC(l); CK(letR___redArg, ok, u, orig_letR___redArg(a, b, m, c1, c2, l, cap())); lean_dec(c1); lean_dec(c2); lean_dec(l); return ret(ok, u, k); }
EXP l_K40W_Flt_ngF(lean_object *x) { FU t; FU u = G(x, t); EACH { u.a.c[i] = -u.a.c[i]; u.b.c[i] = -u.b.c[i]; }
#ifdef CMP
  lean_inc(x); lean_object *o = orig_ngF(x); rep2(K_ngF, !feq(u, o)); lean_dec(o);
#endif
  lean_dec(x); return pkF(u); }
extern "C" LEAN_EXPORT uint8_t l_K40W_Flt_imT(lean_object *x) { FU t; int r = imU(G(x, t)); CB_(imT, r, orig_imT(x)); return r; }
extern "C" LEAN_EXPORT uint8_t l_K40W_Flt_ngT(lean_object *x) { FU t; int r = ngU(G(x, t)); CB_(ngT, r, orig_ngT(x)); return r; }
extern "C" LEAN_EXPORT uint8_t l_K40W_Flt_hoT(lean_object *S0, lean_object *K0, lean_object *K1, lean_object *M0, lean_object *M1, lean_object *P0, lean_object *x, lean_object *z) { FU t1, t2; int r = hoU(toN(S0), toN(K0), toN(K1), toN(M0), toN(M1), toN(P0), G(x, t1), G(z, t2)); CB_(hoT, r, orig_hoT(S0, K0, K1, M0, M1, P0, x, z));
#ifdef CMP
  { FU a1, a2; CB_(bgT, bgU(toN(K1), toN(M1), toN(P0), G(x, a1), G(z, a2)), orig_bgT(K1, M1, P0, x, z)); CB_(bgT, bgU(toN(K1), toN(M1), toN(P0), G(z, a1), G(x, a2)), orig_bgT(K1, M1, P0, z, x)); static u64 nt; nt += bgU(toN(K1), toN(M1), toN(P0), G(x, a1), G(z, a2)); static u64 np; if (++np == 150) fprintf(stderr, "bgT true %llu of 150\n", (unsigned long long)nt); }
#endif
  return r; }
extern "C" LEAN_EXPORT uint8_t l_K40W_Flt_bgT(lean_object *K1, lean_object *M1, lean_object *P0, lean_object *x, lean_object *z) { FU t1, t2; int r = bgU(toN(K1), toN(M1), toN(P0), G(x, t1), G(z, t2)); CB_(bgT, r, orig_bgT(K1, M1, P0, x, z)); return r; }
/* ---- nodN of every version of the planner: 31 registers of the first test ---- */
static lean_obj_res f_node(b_lean_obj_arg t) {
  load(t); ck_(); if (S.r.ck0) t1_(); const R1 &r = S.r; lean_object *v[31]; int n = 0; v[n++] = lean_box(r.ck0); v[n++] = lean_box(r.ckp); v[n++] = lean_box(r.ckq); v[n++] = lean_box(r.ckj); if (!r.ck0) { while (n < 31) v[n++] = lean_box(0); lean_object *o = v[30]; for (int i = 29; i >= 0; i--) o = pr(v[i], o); return o; }
  auto mm_ = [](const M &m) { u64 q[5]; for (int i = 0; i < 5; i++) q[i] = mc(m.d[i]); return pkM(q); };
  v[n++] = pkP(r.rp0a); v[n++] = pkP(r.rp0b); v[n++] = mm_(r.rpm); v[n++] = mkN(r.cp1); v[n++] = mkN(r.cp2); v[n++] = pkP(r.rq0a); v[n++] = pkP(r.rq0b); v[n++] = mm_(r.rqm); v[n++] = mkN(r.cq1); v[n++] = mkN(r.cq2); v[n++] = pkP(r.rj0a); v[n++] = pkP(r.rj0b); v[n++] = mm_(r.rjm); v[n++] = mkN(r.cj1); v[n++] = mkN(r.cj2);
  v[n++] = pkP(r.va); v[n++] = pkP(r.vb); v[n++] = mm_(r.vm); v[n++] = pkP(r.v2a); v[n++] = pkP(r.v2b); v[n++] = mm_(r.v2m); v[n++] = pkP(r.u2a); v[n++] = pkP(r.u2b); v[n++] = mm_(r.u2m); v[n++] = pkP(r.u3a); v[n++] = pkP(r.u3b); v[n++] = mm_(r.u3m);
  lean_object *o = v[30]; for (int i = 29; i >= 0; i--) o = pr(v[i], o); return o;
}
#define NODE(ns) extern "C" LEAN_EXPORT lean_object *l_K40S_##ns##_nodN(lean_object *t) { return f_node(t); }      /* t borrowed */
#include "spaces.inc"
