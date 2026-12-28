// slopes8.inc (2026-12-23): as slopes (order-2 values G, rows bounded one by one), but the second point w lies ON the centre curve (quadratic Taylor polynomials of the leaf): option slo=2
static bool slopes8(const Side &S, const LeafS &L, const D *lo, const D *hi, D MM[6][6], D RR[6][6]) {
  const Dag &F = S.c->F; Box *old = BB; Box B; box_init(B, lo, hi, S.c->eU); size_t n = F.n.size(); static thread_local std::vector<std::array<G, 8>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0);
  D c[3], h[3], sh[3], sc[3]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; sh[t] = L.h[t] > 0 ? (c[t] - L.c[t]) / L.h[t] : 0; sc[t] = L.h[t] > 0 ? h[t] / L.h[t] : 0; }
  G Wc[6]; for (int j = 0; j < 6; j++) { const T3 &q = L.co[j]; G g; memset(&g, 0, sizeof g); g.re = g.bad = false; for (int im = 0; im < 2; im++) { const D *a = im ? q.y : q.x; D *b = im ? g.y : g.x; b[0] = a[0]; for (int t = 0; t < 3; t++) { b[0] += a[1 + t] * sh[t]; b[1 + t] += a[1 + t] * sc[t]; }
      int k = 4; for (int s = 0; s < 3; s++) for (int t = s; t < 3; t++, k++) { b[0] += a[k] * sh[s] * sh[t]; b[1 + s] += a[k] * sc[s] * sh[t]; b[1 + t] += a[k] * sh[s] * sc[t]; b[k] += a[k] * sc[s] * sc[t]; } } Wc[j] = g; }
  for (size_t i = 0; i < n; i++) { const Nd &q = F.n[i]; auto &r = w[i]; for (int k = 1; k < 7; k++) r[k] = gcst(0);
    if (q.o == 'c') r[0] = r[7] = gcst(q.x, q.y); else if (q.o == 'v') { if (q.a < 3) r[0] = r[7] = gpar(q.a); else { int j = q.a - 3; cd z = L.cen[j]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (c[t] - L.c[t]); G g = gcst(z.real(), z.imag()); g.re = false; for (int t = 0; t < 3; t++) { g.x[1 + t] = L.lin[j][t].real() * h[t]; g.y[1 + t] = L.lin[j][t].imag() * h[t]; } g.e = S.rR[j]; g.f = S.rI[j]; r[0] = g; r[7] = Wc[j]; r[1 + j] = gcst(1); occ[i] = 1 << j; } }
    else if (q.o == 'n') { occ[i] = occ[q.a]; for (int k = 0; k < 8; k++) r[k] = gneg(w[q.a][k]); }
    else if (q.o == 'a' || q.o == 's') { occ[i] = occ[q.a] | occ[q.b]; for (int k = 0; k < 8; k++) r[k] = q.o == 'a' ? gadd(w[q.a][k], w[q.b][k]) : gsub(w[q.a][k], w[q.b][k]); }
    else { occ[i] = occ[q.a] | occ[q.b]; r[0] = gmul(w[q.a][0], w[q.b][0]); r[7] = gmul(w[q.a][7], w[q.b][7]); for (int k = 1; k < 7; k++) if (occ[i] >> (k - 1) & 1) r[k] = gadd(gmul(w[q.a][k], w[q.b][0]), gmul(w[q.a][7], w[q.b][k])); } }
  D A[6][6]; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { G s = gcst(a == b ? 1 : 0); for (int i = 0; i < 6; i++) s = gsub(s, gmul(w[F.out[i]][1 + b], gcst(L.Y[a][i].real(), L.Y[a][i].imag()))); MM[a][b] = gab(s) + gdev(s); }
  BB = old; D X2[6][6]; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { A[i][k] = (i == k) - MM[k][i]; X2[i][k] = MM[k][i]; }
  bool ok = solve6(A, X2, 6); for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { D v = X2[i][k]; if (v < 0 && v * L.g[i] > -1e-10 * L.g[k]) v = 0; RR[k][i] = v; if (!(v >= 0)) ok = false; }
  return ok;
}
