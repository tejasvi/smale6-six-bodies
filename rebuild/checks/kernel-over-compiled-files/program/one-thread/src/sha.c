// sha.c: sha256 of the parts of a module file and of a string as hex digits (libcrypto of the Lean toolchain), the layout of a module file, resident memory of the process
#include <lean/lean.h>
#include <lean/version.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>
unsigned char *SHA256(const unsigned char *d, size_t n, unsigned char *md);
static lean_obj_res hex(const unsigned char *m) { char s[65]; for (int i = 0; i < 32; i++) snprintf(s + 2 * i, 3, "%02x", m[i]); return lean_mk_string(s); }
static lean_obj_res fail(const char *w, const char *f) { char b[600]; snprintf(b, sizeof b, "%s: %.500s", w, f); return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(b))); }
// The layout of a module file. First the objects: they stand one behind the other up to the end, and every pointer goes to the start of an object of the same part or of an earlier part, without a circle, so no term contains itself and none reaches into another file. Lean writes an object behind the ones it points to, other programs may write them in another order. Then their sorts, from the root down to the terms: a name stands where a name belongs, with the number of pointers, the size and the tag that Lean writes. What Lean keeps for its extensions is not looked at
enum { HEAD = 88 }; // "olean", format 2 (Lean reads a format 3 too, with other places), 1 for GMP, version and commit of Lean, and at 80 the address for which the file was written
static const char FIRST[40] = "olean\2\1" LEAN_VERSION_STRING, COMMIT[] = GITHASH; // GITHASH comes from build.sh
enum { NAME, STR, NAT, LEVEL, EXPR, LIT, NAMES, LEVELS, RULE, RULES, CVAL, AXV, DEFV, THMV, OPQV, QUOV, INDV, CTOV, RECV, HINTS, CINFO, IMPORT, MODULE, AIMPORT, ANAME, ACINFO, SORTS, ANY = 31 };
typedef struct { uint64_t base; size_t size; const unsigned char *p; uint32_t *sort; } part; // sort: per 8 bytes, bit 31: an object starts here, bits 30 and 29: colours of `circle`, bits below: the sorts under which it is used
// sort, tag, number of pointers, size in 8 bytes, how many small fields (one byte) and their largest values, the sorts of the pointers
static const struct { unsigned char sort, tag, n, len, m, max[3], kid[7]; } SHAPE[] = {
  {NAME, 1, 2, 4, 0, {0}, {NAME, STR}}, {NAME, 2, 2, 4, 0, {0}, {NAME, NAT}},
  {LEVEL, 1, 1, 3, 0, {0}, {LEVEL}}, {LEVEL, 2, 2, 4, 0, {0}, {LEVEL, LEVEL}}, {LEVEL, 3, 2, 4, 0, {0}, {LEVEL, LEVEL}}, {LEVEL, 4, 1, 3, 0, {0}, {NAME}},
  {EXPR, 0, 1, 3, 0, {0}, {NAT}}, {EXPR, 3, 1, 3, 0, {0}, {LEVEL}}, {EXPR, 4, 2, 4, 0, {0}, {NAME, LEVELS}}, {EXPR, 5, 2, 4, 0, {0}, {EXPR, EXPR}},
  {EXPR, 6, 3, 6, 1, {3}, {NAME, EXPR, EXPR}}, {EXPR, 7, 3, 6, 1, {3}, {NAME, EXPR, EXPR}}, {EXPR, 8, 4, 7, 1, {1}, {NAME, EXPR, EXPR, EXPR}},
  {EXPR, 9, 1, 3, 0, {0}, {LIT}}, {EXPR, 10, 2, 4, 0, {0}, {ANY, EXPR}}, {EXPR, 11, 3, 5, 0, {0}, {NAME, NAT, EXPR}},
  {LIT, 0, 1, 2, 0, {0}, {NAT}}, {LIT, 1, 1, 2, 0, {0}, {STR}},
  {NAMES, 1, 2, 3, 0, {0}, {NAME, NAMES}}, {LEVELS, 1, 2, 3, 0, {0}, {LEVEL, LEVELS}}, {RULES, 1, 2, 3, 0, {0}, {RULE, RULES}}, {RULE, 0, 3, 4, 0, {0}, {NAME, NAT, EXPR}},
  {CVAL, 0, 3, 4, 0, {0}, {NAME, NAMES, EXPR}}, {AXV, 0, 1, 3, 1, {1}, {CVAL}}, {DEFV, 0, 4, 6, 1, {2}, {CVAL, EXPR, HINTS, NAMES}}, {THMV, 0, 3, 4, 0, {0}, {CVAL, EXPR, NAMES}},
  {OPQV, 0, 3, 5, 1, {1}, {CVAL, EXPR, NAMES}}, {QUOV, 0, 1, 3, 1, {3}, {CVAL}}, {INDV, 0, 6, 8, 3, {1, 1, 1}, {CVAL, NAT, NAT, NAMES, NAMES, NAT}},
  {CTOV, 0, 5, 7, 1, {1}, {CVAL, NAME, NAT, NAT, NAT}}, {RECV, 0, 7, 9, 2, {1, 1}, {CVAL, NAMES, NAT, NAT, NAT, NAT, RULES}}, {HINTS, 2, 0, 2, 0, {0}, {0}},
  {CINFO, 0, 1, 2, 0, {0}, {AXV}}, {CINFO, 1, 1, 2, 0, {0}, {DEFV}}, {CINFO, 2, 1, 2, 0, {0}, {THMV}}, {CINFO, 3, 1, 2, 0, {0}, {OPQV}}, {CINFO, 4, 1, 2, 0, {0}, {QUOV}},
  {CINFO, 5, 1, 2, 0, {0}, {INDV}}, {CINFO, 6, 1, 2, 0, {0}, {CTOV}}, {CINFO, 7, 1, 2, 0, {0}, {RECV}},
  {IMPORT, 0, 1, 3, 3, {1, 1, 1}, {NAME}}, {MODULE, 0, 5, 7, 1, {1}, {AIMPORT, ANAME, ACINFO, ANAME, ANY}} };
static uint32_t *place(const part *t, int *n, uint64_t v) { // where the object v is noted, when it starts in part n or in an earlier one, and in which part
  for (; *n >= 0 && !(v & 7); --*n) if (v >= t[*n].base && v < t[*n].base + t[*n].size) { uint32_t *s = t[*n].sort + (v - t[*n].base) / 8; return *s >> 31 ? s : 0; }
  return 0;
}
static size_t kids(const unsigned char *p, const uint64_t **a) { // the pointers of an object
  const uint64_t *w = (const uint64_t *)p; *a = w + (p[7] == LeanArray ? 3 : 1);
  return p[7] <= LeanMaxCtorTag ? p[6] : p[7] == LeanArray ? w[1] : p[7] == LeanThunk || p[7] == LeanTask;
}
// a search in depth over all objects of part n: bit 30 says that an object is on the way, bit 29 that nothing behind it comes back
static const char *circle(part *t, int n) {
  const part *x = t + n; const char *bad = 0; size_t top = 0, cap = 1 << 12; struct { size_t q, i; } *w = malloc(cap * sizeof *w); if (!w) return "no memory";
  for (size_t b = HEAD + 8; b < x->size && !bad; b += 8) if (x->sort[b / 8] >> 29 == 4) {
    w[0].q = b; w[0].i = 0; top = 1; x->sort[b / 8] |= 1u << 30;
    while (top && !bad) {
      const uint64_t *a; const size_t q = w[top - 1].q;
      if (w[top - 1].i == kids(x->p + q, &a)) { x->sort[q / 8] ^= 3u << 29; top--; continue; }
      const uint64_t v = a[w[top - 1].i++]; if ((v & 1) || v < x->base || v >= x->base + x->size) continue; // earlier parts were looked at
      int i = n; uint32_t *s = place(t, &i, v); if (!s) { bad = "pointer in an object"; break; }
      if (*s >> 30 & 1) bad = "circle"; else if (!(*s >> 29 & 1)) {
        if (top == cap) { void *m = realloc(w, 2 * cap * sizeof *w); if (!m) { bad = "no memory"; break; } w = m; cap *= 2; }
        *s |= 1u << 30; w[top].q = v - x->base; w[top++].i = 0;
      }
    }
  }
  free(w); return bad;
}
static const char *layout(part *t, int n) {
  const unsigned char *p = t[n].p; const size_t N = t[n].size; size_t q = HEAD + 8; uint64_t root; int fwd = 0;
  if (N < HEAD + 8 || N % 8 || sizeof COMMIT != 41 || memcmp(p, FIRST, 40) || memcmp(p + 40, COMMIT, 40)) return "head, format or version of Lean";
  memcpy(&t[n].base, p + 80, 8); memcpy(&root, p + HEAD, 8); if (t[n].base % 8 || t[n].base + N < N) return "address";
  for (int i = 0; i < n; i++) if (t[n].base < t[i].base + t[i].size && t[i].base < t[n].base + N) return "parts with one address";
  while (q < N) {
    const uint64_t *w = (const uint64_t *)(p + q), *a; const size_t left = (N - q) / 8; const unsigned cs = p[q + 4] | p[q + 5] << 8, k = p[q + 6], tag = p[q + 7]; size_t len, m;
    if ((uint32_t)w[0]) return "reference counter";
    if (tag <= LeanMaxCtorTag) { if (cs % 8 || cs < 8 + 8 * k || cs / 8 > left) return "size of an object"; len = cs; }
    else if (tag == LeanArray) { if (left < 3 || (m = w[1]) != w[2] || m > left - 3) return "size of an array"; len = 24 + 8 * m; }
    else if (tag == LeanScalarArray) { if (left < 3 || w[1] > w[2] || w[2] > 8 * (left - 3)) return "size of an array of numbers"; len = (24 + w[2] * (k & 127) + 7) / 8 * 8; if (len > 8 * left) return "size of an array of numbers"; }
    else if (tag == LeanString) { if (left < 5 || (m = w[1]) < 1 || w[2] != m || m > 8 * (left - 4) || p[q + 32 + m - 1]) return "text"; len = (32 + m + 7) / 8 * 8; }
    else if (tag == LeanMPZ) { int32_t z; memcpy(&z, p + q + 12, 4); if (left < 4 || z < 1 || (size_t)z > left - 3 || w[2] != t[n].base + q + 24 || !w[2 + z] || (z == 1 && w[3] <= LEAN_MAX_SMALL_NAT)) return "form of a large number"; len = 24 + 8 * (size_t)z; }
    else if (tag == LeanThunk || tag == LeanTask) { if (left < 3 || w[2]) return "thunk or task"; len = 24; }
    else return "sort of an object";
    m = kids(p + q, &a); for (size_t i = 0; i < m; i++) if (!(a[i] & 1)) { int e = n; if (a[i] >= t[n].base + q && a[i] < t[n].base + N) fwd = 1; else if (!place(t, &e, a[i])) return "pointer in an object"; }
    t[n].sort[q / 8] = 1u << 31; q += len;
  }
  if (fwd) { const char *e = circle(t, n); if (e) return e; }
  int e = n; return (root & 1) || !place(t, &e, root) ? "root" : 0;
}
// the work list of `sorts`: an object that is used as a sort under which it was not looked at yet
typedef struct { size_t q; int n; unsigned a; } job;
typedef struct { job *w; size_t top, cap; } list;
// a pointer v in part n that is used as sort s
static int use(part *t, int n, list *l, uint64_t v, unsigned s) {
  if (s == ANY) return 1;
  if (v & 1) return s == NAT || (v == 1 && (s == NAME || s == LEVEL || s == NAMES || s == LEVELS || s == RULES)) || (v <= 3 && s == HINTS);
  uint32_t *b = place(t, &n, v); if (!b) return 0;
  if (*b >> s & 1) return 1;
  if (l->top == l->cap) { const size_t c = l->cap ? 2 * l->cap : 1 << 12; void *m = realloc(l->w, c * sizeof *l->w); if (!m) return 0; l->w = m; l->cap = c; }
  *b |= 1u << s; l->w[l->top++] = (job){v - t[n].base, n, s}; return 1;
}
// is the object at place q of part n of sort a? What it points to goes into the list
static int sort1(part *t, list *l, const size_t q, const int n, const unsigned a) {
  const unsigned char *p = t[n].p + q; const uint64_t *w = (const uint64_t *)p; const unsigned cs = p[4] | p[5] << 8, k = p[6], tag = p[7];
  if (a == STR) { size_t m = 0; if (tag != LeanString || k) return 0; for (size_t i = 0; i + 1 < w[1]; i++) m += (p[32 + i] & 0xc0) != 0x80; return m == w[3]; }
  if (a == NAT) return tag == LeanMPZ;
  if (a >= AIMPORT) { if (tag != LeanArray || k) return 0; for (size_t i = 0; i < w[1]; i++) if (!use(t, n, l, w[3 + i], a == AIMPORT ? IMPORT : a == ANAME ? NAME : CINFO)) return 0; return 1; }
  size_t i = 0; const size_t z = sizeof SHAPE / sizeof *SHAPE; while (i < z && (SHAPE[i].sort != a || SHAPE[i].tag != tag)) i++;
  if (i == z || SHAPE[i].n != k || SHAPE[i].len * 8u != cs) return 0;
  for (unsigned j = 0; j < k; j++) if (!use(t, n, l, w[1 + j], SHAPE[i].kid[j])) return 0;
  if (a == EXPR && !tag && (!(w[1] & 1) || w[1] >> 1 >= (1 << 20) - 1)) return 0; // Lean ends the process at a bound variable with such a number
  const unsigned at = a == EXPR ? 16 + 8 * k : 8 + 8 * k; for (unsigned j = 0; j < SHAPE[i].m; j++) if (p[at + j] > SHAPE[i].max[j]) return 0;
  return 1;
}
static const char *sorts(part *t, int c) {
  list l = {0, 0, 0}; int fine = 1; uint64_t root;
  for (int n = 0; n < c && fine; n++) { memcpy(&root, t[n].p + HEAD, 8); fine = use(t, n, &l, root, MODULE); }
  while (fine && l.top) { const job j = l.w[--l.top]; fine = sort1(t, &l, j.q, j.n, j.a); }
  free(l.w); return fine ? 0 : "a name, term or constant has a wrong form";
}
// the parts of one module: hex digits of all sha256 one behind the other, size in bytes. An error when a layout is wrong
LEAN_EXPORT lean_obj_res bulk_sha_parts(b_lean_obj_arg fs) {
  part t[3]; char h[193] = ""; char msg[100]; size_t all = 0; const char *bad = 0, *f = ""; int n = 0, c = (int)lean_array_size(fs); if (c < 1 || c > 3) return fail("one to three parts expected", "");
  for (; n < c && !bad; n++) {
    f = lean_string_cstr(lean_array_get_core(fs, n)); t[n].p = MAP_FAILED; t[n].sort = 0; t[n].size = 0;
    int d = open(f, O_RDONLY | O_CLOEXEC); struct stat st; if (d < 0) { bad = "cannot open"; continue; }
    if (fstat(d, &st) == 0 && st.st_size > 0) { t[n].size = st.st_size; t[n].p = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE | MAP_POPULATE, d, 0); } close(d);
    if (t[n].p == MAP_FAILED) { bad = "empty or cannot be mapped"; continue; }
    t[n].sort = calloc(st.st_size / 8 + 1, 4); const char *e = t[n].sort ? layout(t, n) : "no memory"; if (!e && n == c - 1) e = sorts(t, c); if (e) { snprintf(msg, sizeof msg, "the layout of the file is wrong (%s)", e); bad = msg; }
    unsigned char m[32]; SHA256(t[n].p, t[n].size, m); for (int i = 0; i < 32; i++) snprintf(h + 64 * n + 2 * i, 3, "%02x", m[i]); all += t[n].size;
  }
  lean_obj_res e = bad ? fail(bad, f) : 0; while (n--) { if (t[n].p != MAP_FAILED) munmap((void *)t[n].p, t[n].size); free(t[n].sort); } if (e) return e;
  lean_object *r = lean_alloc_ctor(0, 2, 0); lean_ctor_set(r, 0, lean_mk_string(h)); lean_ctor_set(r, 1, lean_uint64_to_nat((uint64_t)all)); return lean_io_result_mk_ok(r);
}
// sha256 of any file
LEAN_EXPORT lean_obj_res bulk_sha_file(b_lean_obj_arg fn) {
  const char *f = lean_string_cstr(fn); int d = open(f, O_RDONLY | O_CLOEXEC); struct stat st; if (d < 0) return fail("cannot open", f);
  void *p = fstat(d, &st) == 0 && st.st_size > 0 ? mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, d, 0) : MAP_FAILED; close(d); if (p == MAP_FAILED) return fail("cannot map", f);
  unsigned char m[32]; SHA256(p, st.st_size, m); munmap(p, st.st_size); return lean_io_result_mk_ok(hex(m));
}
LEAN_EXPORT lean_obj_res bulk_sha_str(b_lean_obj_arg s) { unsigned char m[32]; SHA256((const unsigned char *)lean_string_cstr(s), lean_string_size(s) - 1, m); return hex(m); }
// a panic of Lean ends the process with code 1. Without this Lean goes on with a default value
LEAN_EXPORT lean_obj_res bulk_strict(void) { lean_set_exit_on_panic(true); return lean_io_result_mk_ok(lean_box(0)); }
// processor time of this thread in microseconds, time of day
LEAN_EXPORT lean_obj_res bulk_cpu(void) { struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return lean_io_result_mk_ok(lean_uint64_to_nat((uint64_t)t.tv_sec * 1000000 + t.tv_nsec / 1000)); }
LEAN_EXPORT lean_obj_res bulk_now(void) { char b[40]; time_t t = time(0); struct tm u; gmtime_r(&t, &u); strftime(b, sizeof b, "%Y-%m-%dT%H:%M:%SZ", &u); return lean_io_result_mk_ok(lean_mk_string(b)); }
// resident memory in kB
LEAN_EXPORT lean_obj_res bulk_rss(void) {
  char b[200]; long v = 0; int k = 0, d = open("/proc/self/statm", O_RDONLY); ssize_t n = d < 0 ? 0 : read(d, b, sizeof b); if (d >= 0) close(d);
  while (k < n && b[k] != ' ') k++;
  for (k++; k < n && b[k] >= '0' && b[k] <= '9'; k++) v = 10 * v + (b[k] - '0');
  return lean_io_result_mk_ok(lean_uint64_to_nat((uint64_t)v * (sysconf(_SC_PAGESIZE) / 1024)));
}
