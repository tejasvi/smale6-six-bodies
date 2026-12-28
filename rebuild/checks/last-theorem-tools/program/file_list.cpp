// file_list.cpp: the list of all files of a proof after some files fell, some were exchanged and some are new
// build: g++ -O2 -std=c++17 -o file_list file_list.cpp       use: file_list BEFORE FALLS EXCHANGED NEW OUT
// One pass over tables sorted by bytes (LC_ALL=C sort): BEFORE = name TAB sha256; FALLS = names that go; EXCHANGED = name TAB sha256 before TAB sha256 after; NEW = name TAB sha256.
// OUT = BEFORE without FALLS, exchanged files with their new sha256, and all of NEW, sorted, every name once.
// It stops (code 2) when a table is not strictly rising, a name of FALLS or EXCHANGED is not in BEFORE, the sha256 before is another one, or a new name stands in BEFORE already.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
struct T { const char *p, *e, *a, *n; size_t nl, ll; const char* name; unsigned long long rows; const char* what;
  void open_(const char* f, const char* w) { what = w; int d = open(f, O_RDONLY); if (d < 0) { perror(f); exit(2); } struct stat s; fstat(d, &s); p = s.st_size ? (const char*)mmap(0, s.st_size, PROT_READ, MAP_PRIVATE | MAP_POPULATE * (s.st_size < 3000000000LL), d, 0) : ""; if (s.st_size) madvise((void*)p, s.st_size, MADV_SEQUENTIAL); e = p + s.st_size; a = p; name = 0; nl = 0; rows = 0; next(); }
  static int cmp(const char* x, size_t a, const char* y, size_t b) { size_t m = a < b ? a : b; int c = memcmp(x, y, m); return c ? c : (a < b ? -1 : a > b); }
  void next() { if (a >= e) { name = 0; return; } const char* o = name; size_t on = nl; const char* q = (const char*)memchr(a, '\n', e - a); if (!q) { fprintf(stderr, "STOP %s: last line without an end\n", what); exit(2); } name = a; ll = q - a; const char* t = (const char*)memchr(a, '\t', ll); nl = t ? t - a : ll; a = q + 1; rows++;
    if (o && cmp(o, on, name, nl) >= 0) { fprintf(stderr, "STOP %s: not strictly rising at row %llu: %.*s\n", what, rows, (int)nl, name); exit(2); } }
};
static char* B; static size_t bn = 0; static FILE* O; const size_t BS = 1 << 26;
static void put(const char* s, size_t n) { if (bn + n > BS) { if (fwrite(B, 1, bn, O) != bn) { perror("write"); exit(2); } bn = 0; } memcpy(B + bn, s, n); bn += n; }
int main(int c, char** v) { if (c != 6) return 1; B = (char*)malloc(BS + 4096); T t, f, x, n; t.open_(v[1], "BEFORE"); f.open_(v[2], "FALLS"); x.open_(v[3], "EXCHANGED"); n.open_(v[4], "NEW"); O = fopen(v[5], "wbx"); if (!O) { perror(v[5]); return 2; }
  unsigned long long keep = 0, ex = 0, exf = 0, fall = 0, nw = 0, bytes = 0;
  auto newbefore = [&](const char* nm, size_t nl) { while (n.name && (!nm || T::cmp(n.name, n.nl, nm, nl) <= 0)) { if (nm && T::cmp(n.name, n.nl, nm, nl) == 0) { fprintf(stderr, "STOP a new name stands in BEFORE: %.*s\n", (int)nl, nm); exit(2); } if (n.ll != n.nl + 65) { fprintf(stderr, "STOP NEW: form\n"); exit(2); } put(n.name, n.ll); put("\n", 1); nw++; bytes += n.ll + 1; n.next(); } };
  while (t.name) { if (t.ll != t.nl + 65) { fprintf(stderr, "STOP BEFORE: form at row %llu\n", t.rows); return 2; }
    if (f.name && T::cmp(f.name, f.nl, t.name, t.nl) < 0) { fprintf(stderr, "STOP a name of FALLS is not in BEFORE: %.*s\n", (int)f.nl, f.name); return 2; }
    if (x.name && T::cmp(x.name, x.nl, t.name, t.nl) < 0) { fprintf(stderr, "STOP a name of EXCHANGED is not in BEFORE: %.*s\n", (int)x.nl, x.name); return 2; }
    bool fl = f.name && T::cmp(f.name, f.nl, t.name, t.nl) == 0, xl = x.name && T::cmp(x.name, x.nl, t.name, t.nl) == 0;
    if (xl) { if (x.ll != x.nl + 130 || memcmp(x.name + x.nl + 1, t.name + t.nl + 1, 64)) { fprintf(stderr, "STOP EXCHANGED: the sha256 before is another one: %.*s\n", (int)x.nl, x.name); return 2; } }
    newbefore(t.name, t.nl); if (fl) { fall++; if (xl) exf++; } else { put(t.name, t.nl + 1); if (xl) { put(x.name + x.nl + 66, 64); ex++; } else { put(t.name + t.nl + 1, 64); keep++; } put("\n", 1); bytes += t.nl + 66; }
    if (fl) f.next(); if (xl) x.next(); t.next(); }
  if (f.name || x.name) { fprintf(stderr, "STOP names left over in FALLS or EXCHANGED: %.*s\n", (int)(f.name ? f.nl : x.nl), f.name ? f.name : x.name); return 2; } newbefore(0, 0);
  if (fwrite(B, 1, bn, O) != bn || fclose(O)) { perror("write"); return 2; }
  printf("FILE_LIST before %llu fall %llu taken over %llu exchanged %llu (%llu more fall) new %llu rows %llu bytes %llu\n", t.rows, fall, keep, ex, exf, nw, keep + ex + nw, bytes); return 0; }
