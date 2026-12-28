#define main xt_main
#include "xt.c"
#undef main
typedef struct { BD B; I l0, X0, Z0, e0; } BB; static BB *T_; static long NB = 0;
static bool one_(BB *b, I cx, I cy, I h, BS *s, long *lf, long long *nm) {
  s->n = 0; *lf = 0; OVF = 0; if (!m1run(true, &b->B, b->l0, b->X0, cx, cy, h, 0, s, lf)) { OVF = 0; return false; }
  OVF = 0; NMUL = 0; long e = rm1(true, &b->B, b->l0, b->X0, 40, s, 0, cx, cy, h); if (OVF || e != s->n) { fprintf(stderr, "reader %ld %ld\n", e, s->n); OVF = 0; return false; } *nm = NMUL; return true; }
int main(void) { D1 = 0; D2 = 12; char c[4];
  while (scanf("%3s", c) == 1) {
    if (c[0] == 'T') { long id; long long v[61]; if (scanf("%ld", &id) != 1) return 2; for (int i = 0; i < 61; i++) if (scanf("%lld", v + i) != 1) return 2; if (id >= NB) { long n = 2 * id + 1024; T_ = realloc(T_, n * sizeof(BB)); NB = n; }
      BB *b = T_ + id; D *d = (D *)&b->B; for (int i = 0; i < 19; i++) d[i] = mk(v[3 * i], v[3 * i + 1], v[3 * i + 2]); b->e0 = v[57]; b->l0 = v[58]; b->X0 = v[59]; b->Z0 = v[60]; continue; }
    if (c[0] != 'M') return 3; long id, cap; long long cx, cy, h, hm, r5, rm; if (scanf("%ld %lld %lld %lld %lld %ld %lld %lld", &id, &cx, &cy, &h, &hm, &cap, &r5, &rm) != 8) return 2;
    BB *b = T_ + id; HMIN = hm < 4096 ? 4096 : hm; LEAFCAP = cap; BS s = {0}, t = {0}; long l1 = 0, l2 = 0; long long n1 = 0, n2 = 0; R5 = r5 * 1e-6; RMAX = -1; bool o1 = one_(b, cx, cy, h, &s, &l1, &n1); R5 = -1; RMAX = rm * 1e-6; if (o1) LEAFCAP = l1; bool o2 = one_(b, cx, cy, h, &t, &l2, &n2);
    if (o1 && (!o2 || l1 <= l2)) { printf("1 %lld %ld %ld ", n1, l1, s.n); hex(stdout, &s); puts(" 5"); } else if (o2) { printf("1 %lld %ld %ld ", n2, l2, t.n); hex(stdout, &t); puts(" 6"); } else puts("0");
    fflush(stdout); free(s.b); free(t.b); }
  return 0; }
