// ---------- at the place where the search of an open side stops: which size of box closes there?  k = smallest number of halvings of all three widths of the leaf box; 99: none up to 2^-44
static int chk7(const std::vector<Side> &SS) { int n = SS.size(); struct Q { int open = 0, k = 99, nop = 0; char why[24]; D rq = 0, c[3]; int faces = 0; }; std::vector<Q> q(n);
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < n; i++) { Out o; const Side &S = SS[i]; side_run(S, o); if (o.boxes > 0) continue; Q &z = q[i]; z.open = 1; LeafS L; leaf_init(S, L); D c[3]; for (int t = 0; t < 3; t++) { c[t] = (o.fl[t] + o.fh[t]) / 2; z.c[t] = c[t]; } if (o.fl[0] <= 0) z.faces |= 1; if (o.fh[2] >= 1) z.faces |= 2;
    for (int k = 0; k <= 44; k++) { D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D w = (S.hi[t] - S.lo[t]) / 2 * pow(2., -k); lo[t] = std::max(S.lo[t], c[t] - w); hi[t] = std::min(S.hi[t], c[t] + w); } Res r; run_box(S, L, lo, hi, r); snprintf(z.why, sizeof z.why, "%s", r.why); z.nop = r.nopen; z.rq = r.rq; if (r.ok) { z.k = k; break; } } }
  std::map<std::string, std::map<int, int>> H; std::map<int, int> A; std::map<std::string, std::map<std::string, int>> Wh; int no = 0;
  for (int i = 0; i < n; i++) if (q[i].open) { no++; int b = q[i].k >= 99 ? 99 : q[i].k / 4 * 4; H[SS[i].tag][b]++; A[b]++; if (q[i].k >= 99) Wh[SS[i].tag][q[i].why]++; }
  printf("CHK7 sides %d open %d; halvings needed at the stopping place (99 = no size closes):", n, no); for (auto &a : A) printf("  %d: %d", a.first, a.second); printf("\n");
  for (auto &h : H) { printf("  %-32s", h.first.c_str()); for (auto &a : h.second) printf("  %d: %d", a.first, a.second); if (Wh.count(h.first)) { printf("   | never:"); for (auto &a : Wh[h.first]) printf(" %s %d", a.first.c_str(), a.second); } printf("\n"); }
  int m = 0; for (int i = 0; i < n && m < abs(O.nd); i++) if (q[i].open && q[i].k >= 99) { m++; printf("    never: %s %s %d at %.9g %.9g %.9g  %s rq %.2g\n", SS[i].tag.c_str(), SS[i].s > 0 ? "S" : "N", SS[i].leaf, q[i].c[0], q[i].c[1], q[i].c[2], q[i].why, q[i].rq); }
  return 0; }
