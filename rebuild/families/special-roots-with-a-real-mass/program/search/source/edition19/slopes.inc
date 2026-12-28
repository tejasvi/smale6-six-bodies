// ---------- slope matrix M = |1 - Y F'| over the leaf's own tube on ANY part [lo, hi] of the leaf (same formulas as before, there: the whole leaf only), R = M (1 - M)^-1; true when R exists and is >= 0
static bool slopes(const Side &S, const LeafS &L, const D *lo, const D *hi, D MM[6][6], D RR[6][6]) {
  const Dag &F = S.c->F; Box *old = BB; Box B; box_init(B, lo, hi, S.c->eU); size_t n = F.n.size(); static thread_local std::vector<std::array<G, 7>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0);
  D c[3], h[3]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; }
  for (size_t i = 0; i < n; i++) { const Nd &q = F.n[i]; auto &r = w[i]; for (int k = 1; k < 7; k++) r[k] = gcst(0);
    if (q.o == 'c') r[0] = gcst(q.x, q.y); else if (q.o == 'v') { if (q.a < 3) r[0] = gpar(q.a); else { int j = q.a - 3; cd z = L.cen[j]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (c[t] - L.c[t]); G g = gcst(z.real(), z.imag()); g.re = false; for (int t = 0; t < 3; t++) { g.x[1 + t] = L.lin[j][t].real() * h[t]; g.y[1 + t] = L.lin[j][t].imag() * h[t]; } g.e = S.rR[j]; g.f = S.rI[j]; r[0] = g; r[1 + j] = gcst(1); occ[i] = 1 << j; } }
    else if (q.o == 'n') { occ[i] = occ[q.a]; for (int k = 0; k < 7; k++) r[k] = gneg(w[q.a][k]); }
    else if (q.o == 'a' || q.o == 's') { occ[i] = occ[q.a] | occ[q.b]; for (int k = 0; k < 7; k++) r[k] = q.o == 'a' ? gadd(w[q.a][k], w[q.b][k]) : gsub(w[q.a][k], w[q.b][k]); }
    else { occ[i] = occ[q.a] | occ[q.b]; r[0] = gmul(w[q.a][0], w[q.b][0]); for (int k = 1; k < 7; k++) if (occ[i] >> (k - 1) & 1) r[k] = gadd(gmul(w[q.a][k], w[q.b][0]), gmul(w[q.a][0], w[q.b][k])); } }
  D A[6][6]; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { G s = gcst(a == b ? 1 : 0); for (int i = 0; i < 6; i++) s = gsub(s, gmul(w[F.out[i]][1 + b], gcst(L.Y[a][i].real(), L.Y[a][i].imag()))); MM[a][b] = gab(s) + gdev(s); }
  BB = old; D X2[6][6]; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { A[i][k] = (i == k) - MM[k][i]; X2[i][k] = MM[k][i]; }       // R (1 - M) = M, transposed
  bool ok = solve6(A, X2, 6); for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { D v = X2[i][k]; if (v < 0 && v * L.g[i] > -1e-10 * L.g[k]) v = 0; RR[k][i] = v; if (!(v >= 0)) ok = false; }   // entries like -1e-20 are rounding, true value 0
  return ok;
}
static D rmax(const LeafS &L, const D RR[6][6]) { D m = 0; for (int a = 0; a < 6; a++) { D s = 0; for (int b = 0; b < 6; b++) s += RR[a][b] * L.g[b]; m = std::max(m, s / L.g[a]); } return m; }
