#include <lean/lean.h>
/* depth of the pass "cheaper leaves": environment SCLO (default 4, 0 = off) */
extern char *getenv(const char *);
extern int atoi(const char *);
static int m = -1;
LEAN_EXPORT lean_object *scl_opt(lean_object *x) { lean_dec(x); if (m < 0) { const char *s = getenv("SCLO"); m = s ? atoi(s) : 4; } return lean_box((size_t)m); }
