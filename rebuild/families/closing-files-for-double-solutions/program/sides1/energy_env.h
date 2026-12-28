// energy_env.h : the energy test of U0AN.EnBoxV2 (engI) on a small box, for the search engines over node_ar.h / node_prog.h .
// Needs only the input and the masses (mu = m5 / m1, la = 1 / bm1); no network, no label, no outer mass, no tau.
// S = 1 + r2 + r3 + mu, Q = r2 + r3 + mu + r2 r3 + (r2 + r3) mu, E = 1 + r2 / d25^2 + r3 / d35^2; tests Re(Q^6 - |la|^4 S^2 |E|^6) > 0 and Re(1 + r2 + r3 - 3 mu) > 0.
// Order of the operations exactly as in Lean. Call after Ms M = masses(E, F, false); the certificate of the box is F (the formula choice, as for the mass rule).
#pragma once
static inline G enGcj(const G &a) { G r = a; for (int k = 0; k < 10; k++) r.y[k] = -r.y[k]; return r; }
static inline W enCj(const W &a) { return wv(enGcj(a.a), a.p, a.q); }
static bool energyBox_old(const Inp &i, const Ms &M, D mar = 2e-3) {          // mar: share of the size of the largest term kept free for rounding
  if (M.mu.a.bad || M.la.a.bad || M.iD.a.bad) return false;
  W r23 = i.r2 + i.r3, S = (K(1) + r23) + M.mu, Q = (r23 + M.mu) + (i.r2 * i.r3 + r23 * M.mu), E = (K(1) + i.r2 * (i.ie * i.ie)) + i.r3 * (i.iff * i.iff);
  W L2 = M.la * enCj(M.la), E2 = E * enCj(E), Q3 = (Q * Q) * Q, A = Q3 * Q3, X = A - (L2 * L2) * ((S * S) * ((E2 * E2) * E2)), Y = (K(1) + r23) - K(3) * M.mu;
  return !X.a.bad && !Y.a.bad && glo(X.a) > mar * gsz(X.a) + 1e-20 && glo(Y.a) > 1e-9;
}
static bool energyBox_new(const Inp &i, const Ms &M, D mar = 2e-3) {          // mar: share of the size of the largest term kept free for rounding
  if (M.mu.a.bad || M.la.a.bad || M.iD.a.bad) return false;
  W r23 = i.r2 + i.r3, S = (K(1) + r23) + M.mu, Q = (r23 + M.mu) + (i.r2 * i.r3 + r23 * M.mu), E = (K(1) + i.r2 * (i.ie * i.ie)) + i.r3 * (i.iff * i.iff);
  W LE = M.la * E, Z = (LE * LE) * E, Q3 = (Q * Q) * Q, A = Q3 * Q3, X = A - (S * S) * (Z * enCj(Z)), Y = (K(1) + r23) - K(3) * M.mu;
  return !X.a.bad && !Y.a.bad && glo(X.a) > mar * gsz(X.a) + 1e-20 && glo(Y.a) > 1e-9;
}
// : old order OR new order ; in Lean the same or: E1L2HD.GenT7.engB
static bool energyBox(const Inp &i, const Ms &M, D mar = 2e-3) { return energyBox_old(i, M, mar) || energyBox_new(i, M, mar); }
