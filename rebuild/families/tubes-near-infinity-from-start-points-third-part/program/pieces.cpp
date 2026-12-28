// pieces SYSTEMS STARTS < blocks > numbers : the packed pieces of tubes, computed again. A piece is a tube around one solution of six equations over a slab of one real variable and a disc of one complex
// variable. Out of a rough start Newton's method gives the solution at the centre and at 16 x 16 points around it; a Fourier transform gives six centre polynomials and the inverse of the matrix of
// derivatives; the table gives the small differences to the numbers that were found first (they depend on the way by which the centre was reached). The 42 bounds of a piece are computed exactly.
// One line a block: number of pieces, stream in hexadecimal digits (table.h) [, places wanted, separated by commas]. One line a piece: the number in hexadecimal digits, "-" = stands elsewhere.
#include <cstdio>
#include <iostream>
#include <memory>
#include <sstream>
#include "table.h"
int main(int argc, char **argv) { if (argc < 3) return 2; auto S = systems(argv[1]); auto A = starts(argv[2]); Grids G; std::ios::sync_with_stdio(false); std::string line; auto w = std::make_unique<Work>(); static TM C[6], Y[36];
  while (std::getline(std::cin, line)) { std::istringstream in(line); int n; std::string h, want; in >> n >> h >> want; std::vector<char> take(n, want.empty()); { std::istringstream z(want); std::string x; while (std::getline(z, x, ',')) take.at(std::stoi(x)) = 1; } int lastw = -1; for (int k = 0; k < n; k++) if (take[k]) lastw = k;
    std::string b; b.reserve(h.size() / 2); auto v = [](char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }; for (size_t i = 0; i + 1 < h.size(); i += 2) b += (char)(v(h[i]) << 4 | v(h[i + 1])); In s(b); Model M; Piece last;
    for (int k = 0; k <= lastw; k++) { if (s.bit(M.same)) { if (take[k]) puts("-"); continue; } Piece p; head(s, M, p, last, [](In &z, Len &l, i128 &x) { x = get(z, l); }); last = p; const System &q = S.at(p.eq);
      if (p.exact) { if (!take[k]) continue; }
      int cC = (p.NC + 1) * (p.NC + 2) / 2, cY = (p.NP + 1) * (p.NP + 2) / 2, ctx = 1; std::vector<Diff> f; f.reserve(6 + 12 * cC + 72 * cY); auto more = [&](Len (*L)[6], int m, int N) { for (int i = 0; i < m; i++) for (int a = 0; a <= N; a++) for (int e = 0; a + e <= N; e++) for (int x = 0; x < 2; x++) f.push_back(undiff(s, M, L[a + e], ctx)); };
      if (p.exact) f.assign(6 + 12 * cC + 72 * cY, Diff{0, 0}); else { for (int i = 0; i < 6; i++) f.push_back(undiff(s, M, M.C[20], ctx)); ctx = 1; more(M.C, 6, p.NC); more(M.Y, 36, p.NP); } if (!take[k]) continue;
      if (!compute(q, A, G, p, *w)) { fprintf(stderr, "a path is lost: this machine computes otherwise\n"); return 3; }
      i128 K[6]; size_t at = 0; for (int i = 0; i < 6; i++) K[i] = add(f[at++], whole(length(w->u[i], p.form & 2))); inverse(p, *w, K);
      auto fill = [&](TM &t, const TM &c, int N) { clear(t); t.n = N + 1; for (int a = 0; a <= N; a++) { t.len[a] = N + 1 - a; for (int e = 0; a + e <= N; e++) { t.c[a][e].r = add(f[at++], c.c[a][e].r); t.c[a][e].i = add(f[at++], c.c[a][e].i); } } };
      for (int i = 0; i < 6; i++) fill(C[i], w->C1[i], p.NC); for (int i = 0; i < 36; i++) fill(Y[i], w->Y1[i], p.NP);
      i128 F[6], B[6][6]; bounds(q.R, p.NV, p.NJ, p.s0, p.hs, p.tr, p.ti, p.rt, C, Y, K, F, B); Bits o; auto part = [&](i128 x, int e) { int z = x ? low0(x) : e; if (z > e) z = e; o.field(x >> z); o.field((i128)1 << (e - z)); };
      o.field(1 + (i128)p.kind); o.field((i128)p.NV); o.field((i128)p.NJ); o.field(p.s0); o.field(p.hs); o.field(p.tr); o.field(p.ti); o.field(p.rt); for (int i = 0; i < 6; i++) o.field(K[i]); part(p.r, 64); part(p.rs, 64); part(p.q, 20); for (int i = 0; i < 8; i++) o.field((i128)q.R.top[i]);
      for (int i = 0; i < 6; i++) o.field(F[i]); for (int i = 0; i < 36; i++) o.field(B[i / 6][i % 6]); for (int i = 0; i < 6; i++) o.field(C[i]); for (int i = 0; i < 36; i++) o.field(Y[i]); puts(o.hex().c_str()); fflush(stdout); } }
  return 0; }
