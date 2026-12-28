// slopes9.inc (2026-12-23): slope matrix M = |1 - Y S(z, w)| with z in the leaf's own tube and w ON the centre curve (quadratic Taylor polynomials of the leaf), first-order forms in the 3 parameters and the 6 complex
// state errors dz_j (|dz_j| <= g_j), products of small terms in the remainder.  The combination of the rows with Y is taken before the bounds, so that the state errors cancel between the rows.
struct F9 { cd c, p[3], s[6]; D e; };
static inline D f9n(const F9 &a, const D *g) { D z = 0; for (int t = 0; t < 3; t++) z += std::abs(a.p[t]); for (int j = 0; j < 6; j++) z += std::abs(a.s[j]) * g[j]; return z; }
static inline F9 f9c(cd c) { F9 r; r.c = c; for (int t = 0; t < 3; t++) r.p[t] = 0; for (int j = 0; j < 6; j++) r.s[j] = 0; r.e = 0; return r; }
static inline F9 f9a(const F9 &a, const F9 &b, D q) { F9 r; r.c = a.c + q * b.c; for (int t = 0; t < 3; t++) r.p[t] = a.p[t] + q * b.p[t]; for (int j = 0; j < 6; j++) r.s[j] = a.s[j] + q * b.s[j]; r.e = a.e + b.e; return r; }
static inline F9 f9k(cd k, const F9 &b) { F9 r; r.c = k * b.c; for (int t = 0; t < 3; t++) r.p[t] = k * b.p[t]; for (int j = 0; j < 6; j++) r.s[j] = k * b.s[j]; r.e = std::abs(k) * b.e; return r; }
static inline F9 f9m(const F9 &a, const F9 &b, const D *g) {
  F9 r; r.c = a.c * b.c; for (int t = 0; t < 3; t++) r.p[t] = a.c * b.p[t] + a.p[t] * b.c; for (int j = 0; j < 6; j++) r.s[j] = a.c * b.s[j] + a.s[j] * b.c; D A = f9n(a, g), Z = f9n(b, g);
  r.e = std::abs(a.c) * b.e + std::abs(b.c) * a.e + a.e * b.e + A * Z + A * b.e + Z * a.e + 1e-15 * (std::abs(a.c) + A) * (std::abs(b.c) + Z); return r; }
static bool slopes9(const Side &S, const LeafS &L, const D *lo, const D *hi, D MM[6][6], D RR[6][6]) {
  const Dag &F = S.c->F; size_t n = F.n.size(); static thread_local std::vector<std::array<F9, 8>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0); const D *g = L.g;
  D c[3], h[3], sh[3], sc[3]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; sh[t] = L.h[t] > 0 ? (c[t] - L.c[t]) / L.h[t] : 0; sc[t] = L.h[t] > 0 ? h[t] / L.h[t] : 0; }
  F9 Z[6], Wc[6];
  for (int j = 0; j < 6; j++) { cd z = L.cen[j]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (c[t] - L.c[t]); Z[j] = f9c(z); for (int t = 0; t < 3; t++) Z[j].p[t] = L.lin[j][t] * h[t]; Z[j].s[j] = 1;
    const T3 &q = L.co[j]; cd b0(q.x[0], q.y[0]), b[3] = {0, 0, 0}; D rem = 0; for (int t = 0; t < 3; t++) { cd a(q.x[1 + t], q.y[1 + t]); b0 += a * sh[t]; b[t] += a * sc[t]; }
    int k = 4; for (int s = 0; s < 3; s++) for (int t = s; t < 3; t++, k++) { cd a(q.x[k], q.y[k]); b0 += a * sh[s] * sh[t]; b[s] += a * sc[s] * sh[t]; b[t] += a * sh[s] * sc[t]; rem += std::abs(a) * sc[s] * sc[t]; }
    Wc[j] = f9c(b0); for (int t = 0; t < 3; t++) Wc[j].p[t] = b[t]; Wc[j].e = rem; }
  for (size_t i = 0; i < n; i++) { const Nd &q = F.n[i]; auto &r = w[i];                       // r[0..5]: slopes, r[6]: value at z, r[7]: value at w
    if (q.o == 'c') { r[6] = r[7] = f9c(cd(q.x, q.y)); } else if (q.o == 'v') { if (q.a < 3) { r[6] = f9c(c[q.a]); r[6].p[q.a] = h[q.a]; r[7] = r[6]; } else { int j = q.a - 3; r[6] = Z[j]; r[7] = Wc[j]; r[j] = f9c(1); occ[i] = 1 << j; } }
    else if (q.o == 'n') { occ[i] = occ[q.a]; for (int k = 0; k < 8; k++) if (k > 5 || occ[i] >> k & 1) r[k] = f9k(-1., w[q.a][k]); }
    else if (q.o == 'a' || q.o == 's') { D sg = q.o == 'a' ? 1 : -1; occ[i] = occ[q.a] | occ[q.b]; for (int k = 0; k < 8; k++) { if (k > 5) { r[k] = f9a(w[q.a][k], w[q.b][k], sg); continue; } if (!(occ[i] >> k & 1)) continue; bool A = occ[q.a] >> k & 1, B = occ[q.b] >> k & 1; r[k] = A && B ? f9a(w[q.a][k], w[q.b][k], sg) : A ? w[q.a][k] : f9k(sg, w[q.b][k]); } }
    else { occ[i] = occ[q.a] | occ[q.b]; r[6] = f9m(w[q.a][6], w[q.b][6], g); r[7] = f9m(w[q.a][7], w[q.b][7], g); for (int k = 0; k < 6; k++) { if (!(occ[i] >> k & 1)) continue; bool A = occ[q.a] >> k & 1, B = occ[q.b] >> k & 1; if (A && B) r[k] = f9a(f9m(w[q.a][k], w[q.b][6], g), f9m(w[q.a][7], w[q.b][k], g), 1); else r[k] = A ? f9m(w[q.a][k], w[q.b][6], g) : f9m(w[q.a][7], w[q.b][k], g); } } }
  D A[6][6]; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { F9 s = f9c(a == b ? 1. : 0.); for (int i = 0; i < 6; i++) if (occ[F.out[i]] >> b & 1) s = f9a(s, f9k(L.Y[a][i], w[F.out[i]][b]), -1); MM[a][b] = std::abs(s.c) + f9n(s, g) + s.e; }
  D X2[6][6]; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { A[i][k] = (i == k) - MM[k][i]; X2[i][k] = MM[k][i]; }
  bool ok = solve6(A, X2, 6); for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { D v = X2[i][k]; if (v < 0 && v * L.g[i] > -1e-10 * L.g[k]) v = 0; RR[k][i] = v; if (!(v >= 0)) ok = false; }
  return ok;
}
