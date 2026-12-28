// certificate.inc : the certificate over one box, NU unknowns; included once for one lift (6 unknowns) and once for two lifts at the same time (11 unknowns).
// Double precision gives the zero at the centre, the inverse of the Jacobian there and the size of the radii; everything that is printed comes out of whole numbers over 2^64.
static const int NU = NU_, N2 = 2 * NU;
typedef array<cd, NU> VU; typedef array<VU, NU> MU; typedef array<double, 3> P3;
struct SL { CT v; array<CT, NU> s; array<char, NU> h; };                                                 // a value and its derivatives by the unknowns (h: which are there)
static void slopes(const Prog& P, int D, vector<CT>& env, bool ser, vector<SL>& V) {
  V.clear(); V.resize(P.p.size()); for (size_t q = 0; q < P.p.size(); q++) { auto& x = P.p[q]; SL& r = V[q]; r.h.fill(0);
    if (x.t == 'v') { r.v = env[x.a]; if (x.a >= NP) { r.h[x.a - NP] = 1; r.s[x.a - NP] = ccst(1, 0); } }
    else if (x.t == 'c') r.v = ccst(x.a, x.b);
    else if (x.t == 'a' || x.t == 's') { SL &a = V[x.a], &b = V[x.b]; bool ad = x.t == 'a'; r.v = ad ? cadd(a.v, b.v) : csub(a.v, b.v); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) r.s[j] = ad ? cadd(a.s[j], b.s[j]) : csub(a.s[j], b.s[j]); else if (a.h[j]) r.s[j] = a.s[j]; else if (b.h[j]) r.s[j] = ad ? b.s[j] : cneg(b.s[j]); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'm') { SL &a = V[x.a], &b = V[x.b]; r.v = cmul(D, a.v, b.v, ser); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) { CT p = cmul(D, a.v, b.s[j], ser), w = cmul(D, a.s[j], b.v, ser); r.s[j] = cadd(p, w); } else if (b.h[j]) r.s[j] = cmul(D, a.v, b.s[j], ser); else if (a.h[j]) r.s[j] = cmul(D, a.s[j], b.v, ser); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'n') { SL& a = V[x.a]; r.v = cneg(a.v); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = cneg(a.s[j]); }
    else { SL& a = V[x.a]; r.v = ckmul(a.v, x.b, x.c); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = ckmul(a.s[j], x.b, x.c); } } }
// ---- in double: rows and Jacobian, inverse, zero ----
static void feval(const Prog& P, const cd* env, VU& F, MU& J) { vector<cd> V(P.p.size()); vector<VU> G(P.p.size()); for (size_t q = 0; q < P.p.size(); q++) { auto& x = P.p[q]; VU& g = G[q]; switch (x.t) {
      case 'v': V[q] = env[x.a]; for (int j = 0; j < NU; j++) g[j] = {x.a - NP == j ? 1. : 0., 0.}; break; case 'c': V[q] = {(double)x.a, (double)x.b}; g.fill({0., 0.}); break;
      case 'a': V[q] = V[x.a] + V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] + G[x.b][j]; break; case 's': V[q] = V[x.a] - V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] - G[x.b][j]; break;
      case 'm': V[q] = V[x.a] * V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * V[x.b] + V[x.a] * G[x.b][j]; break; case 'n': V[q] = -V[x.a]; for (int j = 0; j < NU; j++) g[j] = -G[x.a][j]; break;
      default: { cd k{(double)x.b, (double)x.c}; V[q] = V[x.a] * k; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * k; } } }
  for (int i = 0; i < NU; i++) { F[i] = V[P.o[i]]; J[i] = G[P.o[i]]; } }
static bool inv(MU A, MU& B) { for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) B[i][j] = {i == j ? 1. : 0., 0.}; for (int c = 0; c < NU; c++) { int p = c; for (int i = c; i < NU; i++) if (mag(A[i][c]) > mag(A[p][c])) p = i; if (!(mag(A[p][c]) >= 1e-150)) return false; std::swap(A[c], A[p]); std::swap(B[c], B[p]); cd q = inverse(A[c][c]);
    for (int j = 0; j < NU; j++) A[c][j] = A[c][j] * q, B[c][j] = B[c][j] * q; for (int i = 0; i < NU; i++) if (i != c) { cd f = A[i][c]; if (f.r == 0 && f.i == 0) continue; for (int j = 0; j < NU; j++) A[i][j] = A[i][j] - f * A[c][j], B[i][j] = B[i][j] - f * B[c][j]; } } return true; }
static bool step(const Prog& P, const P3& p, VU& y, VU& d) { cd env[NP + NU]; for (int i = 0; i < 3; i++) env[i] = {p[i], 0.}; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(P, env, F, J); if (!inv(J, Q)) return false; for (int i = 0; i < NU; i++) { cd s{0., 0.}; for (int j = 0; j < NU; j++) s = s + Q[i][j] * F[j]; d[i] = s; } return true; }
static bool newt(const Prog& P, const P3& p, VU& y) { double m = 1; VU d; for (int k = 0; k < 30; k++) { if (!step(P, p, y, d)) return false; double dm = 0, ym = 0; for (int i = 0; i < NU; i++) { y[i] = y[i] - d[i]; dm = max(dm, mag(d[i])); ym = max(ym, mag(y[i])); } m = dm / (1 + ym); if (!(m < 1e3)) return false; if (m < 1e-14) return true; } return m < 1e-10; }
static bool newtq(const Prog& P, const P3& p, VU& y, double& q) { double m = 1, m1 = 0, m2 = 0; VU d; for (int k = 0; k < 12; k++) { if (!step(P, p, y, d)) return false; double dm = 0; for (int i = 0; i < NU; i++) { dm = max(dm, mag(d[i]) / (.02 + mag(y[i]))); y[i] = y[i] - d[i]; } m = dm; if (k == 0) m1 = m; if (k == 1) m2 = m; if (!(m < 1e3)) return false; if (m < 1e-13) break; } q = m1 < 1e-9 ? 0 : m2 / m1; return m < 1e-9; }
static bool track(const Prog& P, const P3& p0, const P3& p1, VU& y) {                                    // the zero followed from the point p0 to the point p1
  double s = 0, ds = .25, sp = -1; VU yp = y; while (s < 1) { double s2 = min(1., s + ds); VU g = y; if (sp >= 0) for (int i = 0; i < NU; i++) { double f = (s2 - s) / (s - sp); cd e = y[i] - yp[i]; g[i] = g[i] + cd{e.r * f, e.i * f}; } P3 p; for (int i = 0; i < 3; i++) p[i] = p0[i] + (p1[i] - p0[i]) * s2; VU w = g; double q = 1; bool ok = newtq(P, p, w, q); double d = 0;
    for (int i = 0; i < NU; i++) d = max(d, mag(w[i] - g[i]) / (.02 + mag(g[i]))); bool e1 = mag(w[1] - g[1]) < .12 * mag(w[1]) && mag(w[1] - y[1]) < .5 * mag(w[1]); if (ok && q < .15 && d < .05 && e1) { yp = y; sp = s; y = w; s = s2; ds *= 1.6; } else { ds *= .5; if (ds < 1e-8) return false; } } return true; }
// ---- the certificate ----
struct Cert { i128 pc[3], h[3]; vector<u128> rad; vector<array<vector<i128>, 2>> X, Y; vector<Hull> H; Hull A2; VU y; };
static CT fixed(cd z) { CT c; c.r = pconst((i128)llround(z.r * 281474976710656.) << 16); c.i = pconst((i128)llround(z.i * 281474976710656.) << 16); return c; }     // 48 binary digits
static double perron(double (*B)[N2]) { double v[N2], w[N2], l = 0; for (double& x : v) x = 1.; for (int k = 0; k < 60; k++) { l = 0; for (int i = 0; i < N2; i++) { double s = 1e-12; for (int j = 0; j < N2; j++) s += B[i][j] * v[j]; w[i] = s; l = max(l, s); } for (int i = 0; i < N2; i++) v[i] = w[i] / l; } return l; }
static void put(CT& x, int part, int k, i128 v, int D) { PM& p = part ? x.i : x.r; i128* c = al<i128>(nm(D)); for (int i = 0; i < nm(D); i++) c[i] = i < nm(p.d) ? p.c[i] : 0; c[k] += v; p = mk(c, D, 0); }
// box: six whole numbers over 2^80; y: a rough zero at the centre; SX, SY: low bits left out of the solution and of the inverse; fix: digits whose rounding went the other way
static bool certificate(const Prog& P, const Prog& C, int nh, const i128* box, VU y, int SX, int SY, const vector<Fix>& fix, Cert& R) {
  AP = 0; bad_ = false; const int gR = 10, gM = 5, cD = 8, yD = 4; P3 p, pc; for (int t = 0; t < 3; t++) p[t] = (double)(box[2 * t] + box[2 * t + 1]) / 2 / 1208925819614629174706176.;
  for (int t = 0; t < 3; t++) { i128 c = (box[2 * t] + box[2 * t + 1]) >> 17; R.pc[t] = c; i128 w = max(box[2 * t + 1] - (c << 16), (c << 16) - box[2 * t]); R.h[t] = (w + 65535) >> 16; pc[t] = (double)c / S64; }
  if (!newt(P, p, y) || !track(P, p, pc, y)) return false; R.y = y; cd env[NP + NU]; for (int i = 0; i < 3; i++) env[i] = {pc[i], 0.}; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(P, env, F, J); if (!inv(J, Q)) return false;
  // solution as a polynomial of degree 8: Newton steps with the fixed inverse Y0, one degree more each time
  vector<CT> X(NU), V; vector<vector<CT>> Y0(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { X[i] = fixed(y[i]); for (int j = 0; j < NU; j++) Y0[i][j] = fixed(Q[i][j]); }
  for (int k = 0; k <= cD + 1; k++) { int D = min(k, cD); vector<CT> e = parEnv(R.pc, R.h); if (D == 0) for (auto& c : e) c.r.d = 0; for (auto& x : X) e.push_back(x); values(P, D, e, true, V); vector<CT> N(NU); for (int a = 0; a < NU; a++) { CT s = czero(); for (int j = 0; j < NU; j++) s = cadd(s, cmul(D, Y0[a][j], V[P.o[j]], true)); N[a] = csub(X[a], s); } X = N; }
  // inverse of the Jacobian as polynomials of degree 4: Y (2 - J Y) at the degrees 0, 0, 1, 3, 4
  vector<SL> S; { vector<CT> e = parEnv(R.pc, R.h); for (auto& x : X) { CT c = ccast(yD, x); c.r.e = c.i.e = 0; c.r.dg = c.i.dg = nullptr; e.push_back(c); } slopes(P, yD, e, true, S); }
  vector<vector<CT>> Y = Y0; for (int D : {0, 0, 1, 3, 4}) { vector<vector<CT>> Z(NU, vector<CT>(NU)), W = Z;
    for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT a = czero(); for (int l = 0; l < NU; l++) { SL& s = S[P.o[i]]; if (!s.h[l]) continue; CT js = ccast(D, s.s[l]); js.r.e = js.i.e = 0; js.r.dg = js.i.dg = nullptr; a = cadd(a, cmul(D, js, Y[l][j], true)); } Z[i][j] = csub(ccst(i == j ? 2 : 0, 0), a); }
    for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT a = czero(); for (int l = 0; l < NU; l++) a = cadd(a, cmul(D, Y[i][l], Z[l][j], true)); W[i][j] = a; } Y = W; }
  vector<CT> XR(NU); vector<vector<CT>> YR(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { XR[i] = rnd(X[i], cD, SX); for (int j = 0; j < NU; j++) YR[i][j] = rnd(Y[i][j], yD, SY); }
  for (auto& f : fix) { if (f.k < 0 || f.k >= nm(f.y ? yD : cD) || f.j < 0 || f.j >= (f.y ? 2 * NU * NU : 2 * NU)) FAIL("correction"); if (f.y) put(YR[f.j / 2 / NU][f.j / 2 % NU], f.j & 1, f.k, (i128)f.d << SY, yD); else put(XR[f.j / 2], f.j & 1, f.k, (i128)f.d << SX, cD); }
  // radii: A = |Y F| at degree 10, B = |1 - Y J| over the whole tube at degree 5; the radii have to satisfy A + B r < r
  vector<CT> eR = parEnv(R.pc, R.h); for (auto& x : XR) eR.push_back(x); values(P, gR, eR, false, V); u128 A[N2]; for (int a = 0; a < NU; a++) { CT s = czero(); for (int j = 0; j < NU; j++) s = cadd(s, cmul(gR, YR[a][j], V[P.o[j]], false)); A[a] = mag1(s.r); A[a + NU] = mag1(s.i); }
  vector<vector<CT>> YM(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) YM[i][j] = ccast(gM, YR[i][j]); static u128 B[N2][N2]; static double Bf[N2][N2]; size_t A1 = AP; vector<CT> e;
  auto tube = [&](const vector<u128>& rad) { e = parEnv(R.pc, R.h); for (int j = 0; j < NU; j++) e.push_back(cwide(ccast(gM, XR[j]), rad[j], rad[j + NU])); };
  auto slope = [&](const vector<u128>& rad) { AP = A1; tube(rad); slopes(P, gM, e, false, S); for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { CT c = ccst(a == b ? 1 : 0, 0); for (int j = 0; j < NU; j++) { SL& s = S[P.o[j]]; if (!s.h[b]) continue; c = csub(c, cmul(gM, YM[a][j], s.s[b], false)); } u128 r = mag1(c.r), i = mag1(c.i); B[a][b] = B[a + NU][b + NU] = r; B[a][b + NU] = B[a + NU][b] = i; }
    for (int a = 0; a < N2; a++) for (int b = 0; b < N2; b++) Bf[a][b] = (double)B[a][b] / S64; };
  slope(vector<u128>(N2, (u128)1 << 24)); double rh = perron(Bf); if (bad_ || rh >= 1) return false; double r[N2];
  auto solve = [&](double f) { for (int i = 0; i < N2; i++) r[i] = (double)A[i]; for (int k = 0; k < 400; k++) { double q[N2], mx = 0, df = 0; for (int i = 0; i < N2; i++) { double s = (double)A[i]; for (int j = 0; j < N2; j++) s += Bf[i][j] * r[j]; q[i] = f * s + 64; mx = max(mx, q[i]); df = max(df, std::fabs(q[i] - r[i]) / q[i]); } for (int i = 0; i < N2; i++) r[i] = q[i]; if (mx > 1e21) return false; if (df < 1e-4) return true; } return true; };
  vector<u128> rad(N2); bool ok = false; for (int k = 0; k < 8 && !ok; k++) { if (k) { rh = perron(Bf); if (rh >= 1) return false; } if (!solve(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1)) return false; for (int i = 0; i < N2; i++) rad[i] = (u128)(1.1 * r[i]) + 2;
    slope(rad); if (bad_) return false; ok = true; for (int a = 0; a < N2; a++) { Acc L; for (int b = 0; b < N2; b++) L.add(B[a][b], rad[b]); L.add(A[a], (u128)1 << 64); if (!(L.fl() < rad[a])) ok = false; } }
  if (!ok) return false; R.rad = rad;
  // values of the coordinates over the tube: centre and size of the rest
  AP = A1; tube(rad); values(C, gM, e, false, V); auto hull = [&](int o, CT& z) { Hull h; h.o = o; h.r = z.r.c[0]; h.i = z.i.c[0]; h.a = n1(z.r) - ab(h.r) + z.r.e; h.b = n1(z.i) - ab(h.i) + z.i.e; return h; }; R.H.clear(); for (int k = 0; k < nh; k++) R.H.push_back(hull(C.o[k], V[C.o[k]])); R.A2 = hull(0, e[3]);
  auto digits = [&](CT& c, int s) { array<vector<i128>, 2> o; PM* q[2] = {&c.r, &c.i}; for (int k = 0; k < 2; k++) for (int i = 0; i < nm(q[k]->d); i++) o[k].push_back(q[k]->c[i] >> s); return o; };
  R.X.clear(); R.Y.clear(); for (int i = 0; i < NU; i++) R.X.push_back(digits(XR[i], SX)); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) R.Y.push_back(digits(YR[i][j], SY)); return true;
}
