#define main xt_main
#include "xt.c"
#undef main
typedef struct { BD B; I l0, X0, Z0; } BB; static BB *T_; static long NB = 0;
int main(int ac, char **av) { if (ac > 1) Y5 = atof(av[1]); if (ac > 2) Y6 = atof(av[2]); if (ac > 3) YW = atof(av[3]); if (ac > 4) DF = atoi(av[4]); if (ac > 5) WS = atoi(av[5]); D1 = 12; D2 = 11; char c[4];
  while (scanf("%3s", c) == 1) {
    if (c[0] == 'B') { long id; long long v[19]; if (scanf("%ld", &id) != 1) return 2; for (int i = 0; i < 19; i++) if (scanf("%lld", v + i) != 1) return 2; if (id >= NB) { long n = 2 * id + 1024; T_ = realloc(T_, n * sizeof(BB)); NB = n; } D u = mk(v[6], v[7], v[8]), M = mM(v[0], v[1]), A = rng(v[2], v[3]), Tt = rng(v[4], v[5]), kd = mKd(M, Tt), ik = mI(kd), aa = mul(u, u); WB w = {v[9], v[10], v[11], v[12], v[13], v[14]}; T_[id].B = mkBD(M, A, aa, kd, ik, w); T_[id].l0 = v[16]; T_[id].X0 = v[17]; T_[id].Z0 = v[18]; OVF = 0; continue; }
    long id, lc; int kd, m; long long cx, cy, h, hm; if (scanf("%ld %d %d %lld %lld %lld %lld %ld", &id, &kd, &m, &cx, &cy, &h, &hm, &lc) != 8) return 2; BB *b = T_ + id; I l = m ? b->l0 : 0, H = m ? b->X0 : b->Z0; BS s = {0}; long lf = 0; LEAFCAP = lc; HMIN = 2 * hm < 4096 ? 4096 : 2 * hm; OVF = 0;
    bool ok = y1run(kd, m, &b->B, l, H, cx, cy, h, 12, &s, &lf); if (ok) { OVF = 0; NMUL = 0; long e = ry1(kd, m, &b->B, l, H, 40, &s, 0, cx, cy, h); if (OVF || e != s.n) { ok = false; fprintf(stderr, "reader %ld %ld\n", e, s.n); } }
    if (ok) { printf("1 %lld %ld ", NMUL, s.n); if (s.n) hex(stdout, &s); else fputs("0", stdout); putchar('\n'); } else puts("0"); fflush(stdout); OVF = 0; free(s.b); }
  return 0; }
