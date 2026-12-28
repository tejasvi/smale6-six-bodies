// ---------- state of the leaf's own certificate in the engine: Newton (nw), slope matrix (mok), largest weighted row sum of M over the whole leaf
static int chk6(const std::vector<Side> &SS) { std::map<std::string, std::array<long, 6>> Z; int n = SS.size(); std::vector<std::array<int, 3>> q(n);
#pragma omp parallel for schedule(dynamic, 16)
  for (int i = 0; i < n; i++) { LeafS L; leaf_init(SS[i], L); D m = 0; if (L.nw) for (int a = 0; a < 6; a++) { D s = 0; for (int b = 0; b < 6; b++) s += L.M[a][b] * L.g[b]; s /= L.g[a]; if (!(s <= m)) m = s; } q[i] = {L.nw, L.nw && L.mok, !(m < 1e9) ? 4 : m < .5 ? 0 : m < 1 ? 1 : m < 4 ? 2 : 3}; }
  for (int i = 0; i < n; i++) { auto &z = Z[SS[i].tag]; z[0]++; if (!q[i][0]) z[1]++; else if (!q[i][1]) z[2]++; if (q[i][0]) { if (q[i][2] >= 1 && q[i][1]) z[3]++; if (q[i][2] == 2) z[4]++; if (q[i][2] >= 3) z[5]++; } }
  long a[6] = {0}; for (auto &z : Z) for (int k = 0; k < 6; k++) a[k] += z.second[k]; printf("CHK6 all %ld: Newton failed %ld, slope matrix refused %ld, accepted with row sum above .5 %ld, row sum 1 to 4 %ld, above 4 %ld\n", a[0], a[1], a[2], a[3], a[4], a[5]);
  for (auto &z : Z) printf("  %-34s %6ld  Newton failed %ld  refused %ld  | row sum 1..4 %ld  >4 %ld\n", z.first.c_str(), z.second[0], z.second[1], z.second[2], z.second[4], z.second[5]); return 0; }
