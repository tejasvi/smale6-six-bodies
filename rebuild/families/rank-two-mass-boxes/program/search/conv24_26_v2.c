#define main pd_main
#include "pd_v22.c"
#undef main
extern int mp_ratio64(int cl, int ch, const u128 *lo, const u128 *hi, int z, double *q);
static unsigned char *IB_, *O_; static long ni, pi_, no, co; static long LV, K24, K26, KS, K243, KC, NL, SUBMAX = 20000;
static void out(unsigned long v, int k) { if (no + k + 8 > co) { co = 2 * co + (1 << 20); O_ = realloc(O_, co); if (!O_) { fprintf(stderr, "memory\n"); exit(3); } } for (int i = 0; i < k; i++) O_[no++] = (v >> i) & 1; }
static unsigned long in(int k) { unsigned long v = 0; if (pi_ + k > ni) { fprintf(stderr, "end of bits\n"); exit(4); } for (int i = 0; i < k; i++) v |= (unsigned long)IB_[pi_++] << i; return v; }
static void cp(int k) { while (k > 0) { int q = k > 32 ? 32 : k; out(in(q), q); k -= q; } }
static long leaves_(const stat *st) { long n = 0; for (int i = 0; i <= 10; i++) n += st->leaf[i]; return n; }
static void walk(blk *B, int cl, int ch, int dep) { if (dep > 900) { fprintf(stderr, "depth\n"); exit(5); } unsigned long v = in(3); 
  if (v) { out(v, 3); int a = (int)v - 1; u128 lo = B->lo[a], hi = B->hi[a], md = (lo + hi) / 2; B->hi[a] = md; walk(B, cl, ch, dep + 1); B->lo[a] = md; B->hi[a] = hi; walk(B, cl, ch, dep + 1); B->lo[a] = lo; return; }
  LV++; int t = (int)in(3), p = (int)in(5);
  if (p == 24 && t == 3) { int z = (int)in(5); double q; K243++; if (z < 15 && mp_ratio64(cl, ch, B->lo, B->hi, z, &q)) { K26++; } else { int y; if (mp_try64(cl, ch, B->lo, B->hi, &y, &q)) { z = y; K26++; KS++; } else { static const int Z7[7] = {0, 0, 0, 0, 0, 0, 0}; stat st = {0}; if (solve(*B, ch, 1, Z7, &st, SUBMAX)) { KC++; NL += leaves_(&st) - 1; for (long i = 0; i < st.n; i++) out(st.b[i], 1); free(st.b); return; } free(st.b); K24++; out(0, 3); out(3 + 8 * 24, 8); out(z, 5); return; } } out(0, 3); out(8 * 26, 8); out(z, 4); return; }
  out(0, 3); out(t + 8 * p, 8);
  if (p < 24) { if (t == 0) cp(48); } else if (p == 24 || p == 29 || p == 30) cp(5); else if (p == 26) { if (t == 0) cp(4); } else if (p == 27 || p == 28) { int n = (int)in(16); out(n, 16); cp(n); } else if (p == 31) cp(7); }
int main(void) { init(); DUMP = 1; AGE = 0; HO = 1; MK = 1; BK = 0; HS = 0; RF = 1; PRC = 0; UNS = 1; V1L = 0; if (getenv("SUBMAX")) SUBMAX = atol(getenv("SUBMAX")); char *ln = 0; size_t cap = 0; ssize_t n; long rows = 0, bad = 0; while ((n = getline(&ln, &cap, stdin)) > 0) { if (ln[0] != 'T' || ln[1] != '\t') { fputs(ln, stdout); continue; }
    char *f[12]; int m = 0; char *q = ln; while (n && (ln[n - 1] == '\n' || ln[n - 1] == '\r')) ln[--n] = 0; for (char *c = strtok(q, "\t"); c && m < 12; c = strtok(0, "\t")) f[m++] = c; int nt = m - 4; if (nt != 4 && nt != 7) { fprintf(stderr, "row with %d fields\n", m); return 2; }
    char k[6][48]; for (int i = 0; i < nt - 1; i++) { strncpy(k[i], f[2 + i], 47); k[i][47] = 0; } int cl = atoi(f[1]), t = atoi(f[nt + 1]); long lv = atol(f[nt + 2]); const char *h = f[nt + 3]; long L = strlen(h); IB_ = realloc(IB_, 4 * L + 8); ni = 4 * L; for (long i = 0; i < L; i++) { char c = h[L - 1 - i]; int d = c <= '9' ? c - '0' : c - 'a' + 10; for (int j = 0; j < 4; j++) IB_[4 * i + j] = (d >> j) & 1; }
    blk B; signs(cl); CLS = cl; setbox(&B, k, nt, t); pi_ = 0; no = 0; long l0 = LV, n0 = NL; walk(&B, cl, t / 2, 0); int ok = in(1) == 1; for (long i = pi_; i < ni; i++) if (IB_[i]) ok = 0; if (!ok || LV - l0 != lv) { bad++; fprintf(stderr, "ROW %ld: closing bit or leaf count wrong (%ld against %ld)\n", rows, LV - l0, lv); }
    out(1, 1); while (no & 3) out(0, 1); printf("T"); for (int i = 1; i < nt + 2; i++) printf("\t%s", f[i]); printf("\t%ld\t", lv + NL - n0); int z = 1; for (long i = no / 4 - 1; i >= 0; i--) { int d = O_[4 * i] + 2 * O_[4 * i + 1] + 4 * O_[4 * i + 2] + 8 * O_[4 * i + 3]; if (d) z = 0; if (!z) putchar("0123456789abcdef"[d]); } putchar('\n'); rows++; }
  fprintf(stderr, "rows %ld bad %ld leaves %ld MINK_24 %ld rewritten %ld (other pair %ld) cut %ld (new leaves %ld) kept_24 %ld\n", rows, bad, LV, K243, K26, KS, KC, NL, K24); return bad ? 1 : 0; }
