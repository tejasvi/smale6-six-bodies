/*
 */
#include "mkcore_v2.c"
int mk_setY(int n, int yd, const i128 *rows) { if (n != gn_ || !GX || yd < 0 || yd > 12) return 1; size_t m = (size_t)n * n * SZ(yd) * 16; i128 *q = malloc(m); if (!q) return 1; memcpy(q, rows, m); free(GY); GY = q; gyd_ = yd; return 0; }
/* entry (i, j), part p of the preconditioner of the last newton: packed value, e, bd (as mk_getX for the centre) */
int mk_getY(int i, int j, int p, int w2, int w3, int wb, unsigned char *o, i128 *eb) { int s = SZ(gyd_); const i128 *x = GY + (size_t)(i * gn_ + j) * s; eb[0] = x[2 * p]; eb[1] = x[2 * p + 1]; return mk_pack(gyd_, w2, w3, wb, x + 4 + (p ? B[gyd_].nm : 0), o); }
