#include <lean/lean.h>
/* environment: x = 0 SCLO depth of the pass "cheaper leaves" (4, 0 = off); 1 SCLC depth of the search with the combined leaf below a kept square (4, 0 = combined leaf off); 2 SCLB tries per kept square (120); 3 SCLP lowest price of a subtree that is tried against one combined leaf (24) */
extern char *getenv(const char *);
extern int atoi(const char *);
static int m[4] = {-1, -1, -1, -1};
static const char *nm[4] = {"SCLO", "SCLC", "SCLB", "SCLP"};
static const int df[4] = {4, 2, 0, 20};
LEAN_EXPORT lean_object *scl_opt(lean_object *x) { size_t i = lean_is_scalar(x) ? lean_unbox(x) : 0; lean_dec(x); if (i > 3) i = 0; if (m[i] < 0) { const char *s = getenv(nm[i]); m[i] = s ? atoi(s) : df[i]; } return lean_box((size_t)m[i]); }
