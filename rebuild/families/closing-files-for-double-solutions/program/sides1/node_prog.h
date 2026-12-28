// written by gen_node_cpp.py from the generator
#pragma once
#include "node_ar.h"
struct Inp { W r2, r3, ir2, a2, ia2, a3, ia3, e, ie, f, iff, d12, d13, d23; };
struct Ed { W r2, r3, ir2, a2, a3, a22, a32, x2, x3, y2, y3, e3, f3, g12, g13, g23, w2, w3, xx, u2, u3, yy, i12, i13, i23, j12, j13, j23, j25, j35; };
struct Ms { W mu, la, y1, yc, iD; };
struct Nw { W w12, w13, w23, w15, w25, w35, c1, c2, c3, c5; };
struct El { W vab, vac, vbc, vna, vnb, vnc, iS, iT; };
struct Vs { W v12, v13, v23, v15, v25, v35, iS, iT; };
struct Rg { W E2, iE, Th, e1, l1; };
struct Lt { W t, mu, y1, yc, ycU, s0, s1, t0, t1, X3, mF, tF, ie2, lw2, w2, la; };
struct Cf { W a0, a3, a4, b0, b1, b2, b3, r0, r1, r2, r4; };
struct Fl { int u2; int w3; int u3; int xx; int yy; int mu; int la; int y1; int net; int uU; };
// squares, cubes, differences and their reciprocals (`i`: `1 / X`, `j`: `1 / Y` of a pair)
static Ed edges(const Inp &i_, Fl &F, bool fix) {
  const W &r2 = i_.r2; const W &r3 = i_.r3; const W &ir2 = i_.ir2; const W &a2 = i_.a2; const W &ia2 = i_.ia2; const W &a3 = i_.a3; const W &ia3 = i_.ia3; const W &e = i_.e; const W &ie = i_.ie; const W &f = i_.f; const W &iff = i_.iff; const W &d12 = i_.d12; const W &d13 = i_.d13; const W &d23 = i_.d23;
  W a22 = (a2 * a2);
  W a32 = (a3 * a3);
  W x2 = (ia2 * ia2);
  W x3 = (ia3 * ia3);
  W e2 = (e * e);
  W f2 = (f * f);
  W y2 = (a22 * (ie * ie));
  W y3 = (a32 * (iff * iff));
  W s12 = (d12 * d12);
  W s13 = (d13 * d13);
  W s23 = (d23 * d23);
  W w2 = (K(1) - x2);
  W u2; { int best = -1; D br = 1e301; int f0 = F.u2; for (int n = 0; n < 2; n++) { if (fix && n != f0) continue; F.u2 = n;
    W u2_n = (F.u2 ? inv((w2 * s12)) : (K(1) - y2));
    D r = rel(u2_n); if (best < 0 || r < br) { best = n; br = r; u2 = u2_n; } } if (fix) best = f0; F.u2 = best; }
  W w3; { int best = -1; D br = 1e301; int f0 = F.w3; for (int n = 0; n < 2; n++) { if (fix && n != f0) continue; F.w3 = n;
    W w3_n = (F.w3 ? inv(((K(1) - y3) * s13)) : (K(1) - x3));
    D r = rel(w3_n); if (best < 0 || r < br) { best = n; br = r; w3 = w3_n; } } if (fix) best = f0; F.w3 = best; }
  W u3; { int best = -1; D br = 1e301; int f0 = F.u3; for (int n = 0; n < 2; n++) { if (fix && n != f0) continue; F.u3 = n;
    W u3_n = (F.u3 ? inv(((K(1) - x3) * s13)) : (K(1) - y3));
    D r = rel(u3_n); if (best < 0 || r < br) { best = n; br = r; u3 = u3_n; } } if (fix) best = f0; F.u3 = best; }
  W xx; { int best = -1; D br = 1e301; int f0 = F.xx; for (int n = 0; n < 2; n++) { if (fix && n != f0) continue; F.xx = n;
    W xx_n = (F.xx ? inv(((y2 - y3) * s23)) : (x2 - x3));
    D r = rel(xx_n); if (best < 0 || r < br) { best = n; br = r; xx = xx_n; } } if (fix) best = f0; F.xx = best; }
  W yy; { int best = -1; D br = 1e301; int f0 = F.yy; for (int n = 0; n < 2; n++) { if (fix && n != f0) continue; F.yy = n;
    W yy_n = (F.yy ? inv(((x2 - x3) * s23)) : (y2 - y3));
    D r = rel(yy_n); if (best < 0 || r < br) { best = n; br = r; yy = yy_n; } } if (fix) best = f0; F.yy = best; }
  return Ed{r2, r3, ir2, a2, a3, a22, a32, x2, x3, y2, y3, (e2 * e), (f2 * f), (s12 * d12), (s13 * d13), (s23 * d23), w2, w3, xx, u2, u3, yy, (u2 * s12), (u3 * s13), (yy * s23), (w2 * s12), (w3 * s13), (xx * s23), (x2 * e2), (x3 * f2)};
}
// mass of body 5, `la = 1 / m1`, `y1 = la Y1`, `yc = la Yc / m5`
static int Y1F = 1;      // forms 4, 5 of y1 : both equations of motion of body 2 / body 3, y1 = h2 - c2 y2 = - h3 - c3 y3 with c2 = la - mu e^3, c3 = la - mu f^3 from small terms
static Ms masses(const Ed &E_, Fl &F, bool fix) {
  const W &r2 = E_.r2; const W &r3 = E_.r3; const W &ir2 = E_.ir2; const W &a2 = E_.a2; const W &a3 = E_.a3; const W &a22 = E_.a22; const W &a32 = E_.a32; const W &x2 = E_.x2; const W &x3 = E_.x3; const W &y2 = E_.y2; const W &y3 = E_.y3; const W &e3 = E_.e3; const W &f3 = E_.f3; const W &g12 = E_.g12; const W &g13 = E_.g13; const W &g23 = E_.g23; const W &w2 = E_.w2; const W &w3 = E_.w3; const W &xx = E_.xx; const W &u2 = E_.u2; const W &u3 = E_.u3; const W &yy = E_.yy; const W &i12 = E_.i12; const W &i13 = E_.i13; const W &i23 = E_.i23; const W &j12 = E_.j12; const W &j13 = E_.j13; const W &j23 = E_.j23; const W &j25 = E_.j25; const W &j35 = E_.j35;
  W c1 = ((r2 * (g12 * w2)) + (r3 * (g13 * w3)));
  W c2 = (((r3 * (g23 * xx)) - (g12 * w2)) * a22);
  W h1 = ((r2 * (g12 * u2)) + (r3 * (g13 * u3)));
  W h2 = ((r3 * (g23 * yy)) - (g12 * u2));
  W h3 = ((g13 * u3) + (r2 * (g23 * yy)));
  W e31 = (e3 - K(1));
  W f31 = (f3 - K(1));
  W iD, N, mu; { int best = -1; D br = 1e301; int f0 = F.mu; for (int n = 0; n < 5; n++) { if (fix && n != f0) continue; F.mu = n;
    W iD_n = inv((F.mu == 0 ? (e31 * y2) : (F.mu == 1 ? ((f31 * y3) - (e31 * y2)) : (F.mu == 2 ? e31 : (F.mu == 3 ? f31 : e31)))));
    W N_n = (F.mu == 0 ? ((h1 - h2) - (c1 * u2)) : (F.mu == 1 ? ((h2 + h3) + (-(c1 * yy))) : (F.mu == 2 ? (((a22 * (g12 - g23)) + ((g13 - g12) * (K(1) + (r2 * x2)))) + ((r2 * (g12 - g23)) + (r3 * (g13 - g23)))) : (F.mu == 3 ? (((a32 * (g13 - g23)) + ((g12 - g13) * (K(1) + (r3 * x3)))) + ((r3 * (g13 - g23)) + (r2 * (g12 - g23)))) : (c1 - c2)))));
    W mu_n = (N_n * iD_n);
    D r = rel(mu_n); if (best < 0 || r < br) { best = n; br = r; iD = iD_n; N = N_n; mu = mu_n; } } if (fix) best = f0; F.mu = best; }
  W la; { int best = -1; D br = 1e301; int f0 = F.la; for (int n = 0; n < 3; n++) { if (fix && n != f0) continue; F.la = n;
    W la_n = (F.la == 0 ? (c1 + mu) : (F.la == 1 ? (c2 + (mu * e3)) : ((mu * f3) - (((g13 * w3) + (r2 * (g23 * xx))) * a32))));   // third form: equation of motion of body 3 
    D r = rel(la_n); if (best < 0 || r < br) { best = n; br = r; la = la_n; } } if (fix) best = f0; F.la = best; }
  W y1; { int best = -1; D br = 1e301; int f0 = F.y1; for (int n = 0; n < (Y1F ? 6 : 4); n++) { if (fix && n != f0) continue; F.y1 = n;
    W y1_n = (F.y1 == 4 ? (h2 - (c2 * y2)) : F.y1 == 5 ? ((((g13 * w3) + (r2 * (g23 * xx))) * a32) * y3) - h3 : F.y1 == 0 ? (h1 - c1) : (F.y1 == 1 ? ((r2 * (g12 * (x2 - y2))) + (r3 * (g13 * (x3 - y3)))) : (F.y1 == 2 ? (h2 + (((mu * e3) - la) * y2)) : ((-h3) + (((mu * f3) - la) * y3)))));
    D r = rel(y1_n); if (best < 0 || r < br) { best = n; br = r; y1 = y1_n; } } if (fix) best = f0; F.y1 = best; }
  return Ms{mu, la, y1, (y1 + (K(1) + ((r2 * (e3 * y2)) + (r3 * (f3 * y3))))), iD};
}
// conductances and sources of the network
static Nw netw(const Ed &E_, const Ms &M_) {
  const W &r2 = E_.r2; const W &r3 = E_.r3; const W &ir2 = E_.ir2; const W &a2 = E_.a2; const W &a3 = E_.a3; const W &a22 = E_.a22; const W &a32 = E_.a32; const W &x2 = E_.x2; const W &x3 = E_.x3; const W &y2 = E_.y2; const W &y3 = E_.y3; const W &e3 = E_.e3; const W &f3 = E_.f3; const W &g12 = E_.g12; const W &g13 = E_.g13; const W &g23 = E_.g23; const W &w2 = E_.w2; const W &w3 = E_.w3; const W &xx = E_.xx; const W &u2 = E_.u2; const W &u3 = E_.u3; const W &yy = E_.yy; const W &i12 = E_.i12; const W &i13 = E_.i13; const W &i23 = E_.i23; const W &j12 = E_.j12; const W &j13 = E_.j13; const W &j23 = E_.j23; const W &j25 = E_.j25; const W &j35 = E_.j35; const W &mu = M_.mu; const W &la = M_.la; const W &y1 = M_.y1; const W &yc = M_.yc; const W &iD = M_.iD;
  W r2g = (r2 * g12);
  W r3g = (r3 * g13);
  W h = ((K(2) * la) + (g12 + r2g));
  W me3 = (mu * e3);
  return Nw{((r2g * w2) * j12), ((r3g * w3) * j13), ((((r2 * r3) * g23) * xx) * j23), mu, (((r2 * me3) * x2) * j25), ((((r3 * mu) * f3) * x3) * j35), (r2 * (h + (r3g + mu))), (-(r2 * (h + ((r3 * g23) + me3)))), ((r2 * r3) * (g23 - g13)), ((r2 * mu) * (e3 - K(1)))};
}
// node `n` eliminated, nodes `a, b, c` left
static El elim(const W &wna, const W &wnb, const W &wnc, const W &wab, const W &wac, const W &wbc, const W &cn, const W &ca, const W &cb, const W &cc) {
  
  W iS = inv((wna + (wnb + wnc)));
  W pa = (wna * iS);
  W pb = (wnb * iS);
  W pc = (wnc * iS);
  W ab = (wab + (wna * pb));
  W ac = (wac + (wna * pc));
  W bc = (wbc + (wnb * pc));
  W ka = (ca + (pa * cn));
  W kb = (cb + (pb * cn));
  W kc = (cc + (pc * cn));
  W iT = inv(((ab * (ac + bc)) + (ac * bc)));
  W vab = (((ka * bc) - (kb * ac)) * iT);
  W vac = (((ka * bc) - (kc * ab)) * iT);
  W vbc = (((kb * ac) - (kc * ab)) * iT);
  W s = (cn * iS);
  return El{vab, vac, vbc, (s - ((pb * vab) + (pc * vac))), (s + ((pa * vab) - (pc * vbc))), (s + ((pa * vac) + (pb * vbc))), iS, iT};
}
// the quadratic and the cubic form of the left vector, rows `e1`, `l1` of body 1
static Rg sums(const Ed &E_, const Ms &M_, const Vs &V_) {
  const W &r2 = E_.r2; const W &r3 = E_.r3; const W &ir2 = E_.ir2; const W &a2 = E_.a2; const W &a3 = E_.a3; const W &a22 = E_.a22; const W &a32 = E_.a32; const W &x2 = E_.x2; const W &x3 = E_.x3; const W &y2 = E_.y2; const W &y3 = E_.y3; const W &e3 = E_.e3; const W &f3 = E_.f3; const W &g12 = E_.g12; const W &g13 = E_.g13; const W &g23 = E_.g23; const W &w2 = E_.w2; const W &w3 = E_.w3; const W &xx = E_.xx; const W &u2 = E_.u2; const W &u3 = E_.u3; const W &yy = E_.yy; const W &i12 = E_.i12; const W &i13 = E_.i13; const W &i23 = E_.i23; const W &j12 = E_.j12; const W &j13 = E_.j13; const W &j23 = E_.j23; const W &j25 = E_.j25; const W &j35 = E_.j35; const W &mu = M_.mu; const W &la = M_.la; const W &y1 = M_.y1; const W &yc = M_.yc; const W &iD = M_.iD; const W &v12 = V_.v12; const W &v13 = V_.v13; const W &v23 = V_.v23; const W &v15 = V_.v15; const W &v25 = V_.v25; const W &v35 = V_.v35; const W &iS = V_.iS; const W &iT = V_.iT;
  W U12 = ((r2 * g12) * (w2 * u2));
  W U13 = ((r3 * g13) * (w3 * u3));
  W U23 = (((r2 * r3) * g23) * (xx * yy));
  W U25 = (((r2 * mu) * e3) * (x2 * y2));
  W U35 = (((r3 * mu) * f3) * (x3 * y3));
  W p12 = (-(K(3) * ((K(1) + r2) * i12)));
  W p13 = (-(K(3) * (r2 * i13)));
  W p15 = (-(K(3) * r2));
  W p23 = (K(3) * i23);
  W p25 = (K(3) * a22);
  W q12 = (v12 * j12);
  W q13 = (v13 * j13);
  W q23 = (v23 * j23);
  W q25 = (v25 * j25);
  W q35 = (v35 * j35);
  W s35 = (U35 * (q35 * q35));
  W E2 = ((((U12 * (p12 + q12)) * (p12 - q12)) + ((U13 * (p13 + q13)) * (p13 - q13))) + ((((U23 * (p23 + q23)) * (p23 - q23)) + ((mu * (p15 + v15)) * (p15 - v15))) + (((U25 * (p25 + q25)) * (p25 - q25)) - s35)));
  W Th = ((((U12 * (p12 + q12)) * ((K(5) * ((p12 * p12) + (q12 * q12))) - (K(2) * (p12 * q12)))) + ((U13 * (p13 + q13)) * ((K(5) * ((p13 * p13) + (q13 * q13))) - (K(2) * (p13 * q13))))) + ((((U23 * (p23 + q23)) * ((K(5) * ((p23 * p23) + (q23 * q23))) - (K(2) * (p23 * q23)))) + ((mu * (p15 + v15)) * ((K(5) * ((p15 * p15) + (v15 * v15))) - (K(2) * (p15 * v15))))) + (((U25 * (p25 + q25)) * ((K(5) * ((p25 * p25) + (q25 * q25))) - (K(2) * (p25 * q25)))) + (K(5) * (s35 * q35)))));
  W ml = (((U12 * (q12 + (K(3) * p12))) * i12) + (((U13 * (q13 + (K(3) * p13))) * i13) + (mu * (v15 + (K(3) * p15)))));
  return Rg{E2, inv(E2), Th, (ml + (K(2) * (la * v15))), (((K(1) + (r2 + r3)) * ml) + (K(2) * (la * ((r2 * v12) + (r3 * v13)))))};
}
// the letters without label; `sa2, sa3`: `a2p = - a2`, `a3p = - a3`; `se2, se3`: `eps = -1`, `eps3 = -1`; `sr`: `rho^3 = - i t`
static Lt lets(const Ed &E_, const Ms &M_, const Rg &G_, Fl &F, bool fix, const W &t, bool sa2, bool sa3, bool se2, bool se3, bool sr) {
  const W &r2 = E_.r2; const W &r3 = E_.r3; const W &ir2 = E_.ir2; const W &a2 = E_.a2; const W &a3 = E_.a3; const W &a22 = E_.a22; const W &a32 = E_.a32; const W &x2 = E_.x2; const W &x3 = E_.x3; const W &y2 = E_.y2; const W &y3 = E_.y3; const W &e3 = E_.e3; const W &f3 = E_.f3; const W &g12 = E_.g12; const W &g13 = E_.g13; const W &g23 = E_.g23; const W &w2 = E_.w2; const W &w3 = E_.w3; const W &xx = E_.xx; const W &u2 = E_.u2; const W &u3 = E_.u3; const W &yy = E_.yy; const W &i12 = E_.i12; const W &i13 = E_.i13; const W &i23 = E_.i23; const W &j12 = E_.j12; const W &j13 = E_.j13; const W &j23 = E_.j23; const W &j25 = E_.j25; const W &j35 = E_.j35; const W &mu = M_.mu; const W &la = M_.la; const W &y1 = M_.y1; const W &yc = M_.yc; const W &iD = M_.iD; const W &E2 = G_.E2; const W &iE = G_.iE; const W &Th = G_.Th; const W &e1 = G_.e1; const W &l1 = G_.l1;
  W c = (sr ? (-(wv(gcst(0.0, 1.0)) * t)) : (wv(gcst(0.0, 1.0)) * t));
  W W1 = (K(1) - c);
  W A2 = (sa2 ? (-a2) : a2);
  W A3 = (sa3 ? (-a3) : a3);
  W a23 = (a22 * A2);
  W a33 = (a32 * A3);
  W W2 = (a23 * (K(1) - (se2 ? (-c) : c)));
  W w = (W2 - W1);
  W q2 = (r2 * A2);
  W q3 = (r3 * A3);
  W U; { int best = -1; D br = 1e301; int f0 = F.uU; for (int n = 0; n < 2; n++) { if (fix && n != f0) continue; F.uU = n;
    W U_n = (F.uU ? (c * (K(1) + ((se2 ? (-q2) : q2) + (se3 ? (-q3) : q3)))) : (K(1) + (q2 + q3)));
    D r = rel(U_n); if (best < 0 || r < br) { best = n; br = r; U = U_n; } } if (fix) best = f0; F.uU = best; }
  W m2 = (r2 * a23);
  W m3 = (r3 * a33);
  W Y1 = (y1 + la);
  W Y2 = (q2 * (y1 + (la * y2)));
  W Y3 = (q3 * (y1 + (la * y3)));
  W wr = (w * r2);
  W wi = (wr * iE);
  W X3 = ((K(27) * ((r2 * ((W2 * a22) + (r2 * W1))) * iE)) - ((wi * Th) * iE));
  W ww = (w * w);
  return Lt{t, mu, y1, yc, (yc * U), (K(1) + (m2 + m3)), (c * (K(1) + ((se2 ? (-m2) : m2) + (se3 ? (-m3) : m3)))), (Y1 + (Y2 + Y3)), (c * (Y1 + ((se2 ? (-Y2) : Y2) + (se3 ? (-Y3) : Y3)))), X3, (mu * (W1 - (wi * e1))), (t * ((wi * l1) - ((K(1) + (r2 + r3)) * W1))), ((ir2 * ir2) * E2), (la * ww), ww, la};
}
// the coefficients of the three polynomials for one label: `r = rK`, `z = zeta`, `al ^ 2 = (1 + r) (1 + r z)`
static Cf coef(const Lt &L_, const W &r, const W &z, const W &al) {
  const W &t = L_.t; const W &mu = L_.mu; const W &y1 = L_.y1; const W &yc = L_.yc; const W &ycU = L_.ycU; const W &s0 = L_.s0; const W &s1 = L_.s1; const W &t0 = L_.t0; const W &t1 = L_.t1; const W &X3 = L_.X3; const W &mF = L_.mF; const W &tF = L_.tF; const W &ie2 = L_.ie2; const W &lw2 = L_.lw2; const W &w2 = L_.w2; const W &la = L_.la;
  W o = (K(1) + r);
  W rz = (r * z);
  W orz = (o * (K(1) + rz));
  W om = (K(1) - (r * rz));
  W S = (s0 + (rz * s1));
  W Yh = (t0 + (r * t1));
  W at3 = (orz * al);
  W V = ((t * yc) - (at3 * y1));
  W be = (ie2 * V);
  W ob = (om * be);
  W g = (((V * mu) * X3) - (K(3) * (((at3 - t) * mF) + tF)));
  W oz3 = ((orz * orz) * orz);
  W mlw = (mu * lw2);
  W wl = (((K(27) * mlw) * (la * (w2 * w2))) * oz3);
  W w4o = ((lw2 * w2) * oz3);
  W w9 = (K(9) * (w4o * be));
  return Cf{(-((ob * ob) * ob)), (at3 * wl), ((t * o) * wl), (-(ob * ycU)), (-(ob * Yh)), (-((K(3) * (at3 * mlw)) * S)), (mlw * ((om * g) - (K(3) * ((t * o) * S)))), (-(((om * om) * S) * ((be * be) * be))), (-(w9 * ycU)), (-(w9 * Yh)), (((K(9) * mlw) * w4o) * g)};
}
