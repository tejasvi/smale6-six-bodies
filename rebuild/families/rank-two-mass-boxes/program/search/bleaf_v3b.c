#include <stdio.h>
#include "bulkcore_v1.c"
#include "nl_v2.c"
int bl_try(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, double *mg, int *ax, long long *cert) {
  ensure(); if (!ONE.k) { cst_(&ONE, 1, 0, 0); cst_(&TWO, 2, 0, 0); } big T[25]; memset(T, 0, sizeof T); const big O4 = (big)1 << 98; T[0] = -97; for (int i = 0; i < 3; i++) { T[1 + i] = (big)lo[i] + (big)hi[i]; T[4 + i] = (big)hi[i] - (big)lo[i]; }
  for (int w = 0; w < 2; w++) { big a = (big)hi[3 + 2 * w] - (big)lo[3 + 2 * w], b = (big)hi[4 + 2 * w] - (big)lo[4 + 2 * w]; T[7 + 9 * w] = (big)lo[3 + 2 * w] + (big)hi[3 + 2 * w] - O4; T[8 + 9 * w] = (big)lo[4 + 2 * w] + (big)hi[4 + 2 * w] - O4; T[15 + 9 * w] = a > b ? a : b; }
  static __thread reg in[8]; reg R[5]; forms(in, T); for (int i = 0; i < 5; i++) R[i] = in[i]; if (ch) { reg IE; inv_(&IE, in + 3); *mg = 0; *ax = 3; if (IE.g >= GX) return 0; if (ch == 1) { R[3] = IE; mul(R + 4, in + 4, &IE); } else { mul(R + 3, in + 4, &IE); R[4] = IE; } }
  big L[80]; int r = nl_core(R, cl, 0, L, mg, ax); if (r && cert) { if (L[11] == 0) memset(&NLP, 0, sizeof NLP); int k = 0; for (int i = 0; i < 11; i++) cert[k++] = (long long)L[i]; cert[k++] = NLP.w; cert[k++] = NLP.e1; cert[k++] = NLP.e2; for (int a = 0; a < 2; a++) for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int c = 0; c < 2; c++) cert[k++] = NLP.R[a][i][j][c]; } return r; }
#include "linleaf_v2.c"

int bl_try64(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, double *mg, int *ax, long long *cert) { unsigned __int128 a[7], b[7]; for (int i = 0; i < 7; i++) { a[i] = lo[i] << 32; b[i] = hi[i] << 32; } return bl_try(cl, ch, a, b, mg, ax, cert); }
