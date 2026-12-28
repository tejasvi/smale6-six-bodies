// tree.h: one tree of tiles: its text, the boxes of its tiles, and the zero of a tile foretold from an earlier tile
#include "radii.h"
struct Tree {
  std::string name, shape;                        // shape: the cuts from the top, first half before second half; X, Y = halved in x2, in x3, L = a tile
  int chart, kind, each;                          // each: tiles in one data file
  bool sky;
  I box[4];                                       // x2 from, to; x3 from, to
};
struct Knot { char kind; int a, b; I box[4]; int leaf; };
static bool knots(const Tree& T, std::vector<Knot>& K, std::vector<int>& post) {      // numbered from the top in the order of shape
  K.assign(T.shape.size(), Knot());
  post.clear();
  size_t next = 0;
  int leaves = 0;
  struct Frame { int k, state; };
  std::vector<Frame> st;
  auto open = [&](const I* b) {
    int k = (int)next++;
    K[k].kind = T.shape[k], K[k].leaf = -1;
    memcpy(K[k].box, b, sizeof K[k].box);
    st.push_back({k, 0});
    return k;
  };
  if (T.shape.empty()) return false;
  open(T.box);
  while (!st.empty()) {
    Frame& f = st.back();
    Knot& n = K[f.k];
    if (n.kind == 'L') { n.leaf = leaves++, post.push_back(f.k), st.pop_back(); continue; }
    if (f.state == 2) { post.push_back(f.k), st.pop_back(); continue; }
    int d = n.kind == 'X' ? 0 : 2, me = f.k, second = f.state++;
    I mid = (n.box[d] + n.box[d + 1]) >> 1, b[4];
    memcpy(b, n.box, sizeof b);
    b[second ? d : d + 1] = mid;
    if (next >= K.size()) return false;
    int k = open(b);
    (second ? K[me].b : K[me].a) = k;
  }
  return next == K.size();
}
static std::string shard(const Tree& T, int s) {
  char b[16];
  snprintf(b, sizeof b, ".S%03d", s);
  return T.name + b;
}
static void put4(std::string& s, const I* b, const char* open = " (", const char* close = ")") {
  for (int k = 0; k < 4; k++) s += open, put(s, b[k]), s += close;
}
static std::string treeFile(const Tree& T, const std::vector<Knot>& K, const std::vector<int>& post) {
  const Chart& C = CHARTS[T.chart];
  std::string lib = C.lib, rows = C.rows, me = T.name + ".Tree", s = "import " + lib + "\nimport CTK.SeamV1\n";
  int tiles = 0;
  for (auto& k : K) tiles += k.kind == 'L';
  for (int f = 0; f * T.each < tiles; f++) s += "import " + shard(T, f) + "\n";
  s += "\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option Elab.async false\n\nnamespace " + me + "\nopen HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 " + lib + " CTK.LeafV1 CTK.SeamV1\n\n";
  static const char* nm[4] = {"xLo", "xHi", "yLo", "yHi"};
  for (int k = 0; k < 4; k++) s += std::string("noncomputable def ") + nm[k] + " : Int := ", put(s, T.box[k]), s += "\n";
  s += "\n";
  auto tile = [&](const Knot& n) { return shard(T, n.leaf / T.each) + ".t" + std::to_string(n.leaf % T.each); };
  for (int i : post) {
    const Knot& n = K[i];
    s += "noncomputable def n" + std::to_string(i) + " : SheetTree := SheetTree.";
    if (n.kind == 'L') { s += "leaf " + tile(n) + "\n"; continue; }
    int d = n.kind == 'X' ? 0 : 2;
    s += n.kind == 'X' ? "splitX (" : "splitY (", put(s, (n.box[d] + n.box[d + 1]) >> 1), s += ") n" + std::to_string(n.a) + " n" + std::to_string(n.b) + "\n";
  }
  s += "\nnoncomputable def tr : SheetTree := n0\n\ntheorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel\n\n";
  for (int i : post) {
    const Knot& n = K[i];
    std::string me = "n" + std::to_string(i);
    bool x = n.kind == 'X';
    std::string a = "n" + std::to_string(n.a), b = "n" + std::to_string(n.b);
    if (n.kind != 'L') {
      std::string p = x ? ".rightEdge" : ".topEdge", q = x ? ".leftEdge" : ".botEdge";
      s += "theorem " + me + "_st : checkSeamStrip" + (x ? "X" : "Y") + "Fuel (" + a + p + ".length + " + b + q + ".length + 1) " + a + p + " " + b + q;
      for (int k = 0; k < 2; k++) s += " (", put(s, n.box[(x ? 2 : 0) + k]), s += ")";
      s += " = true := by decide +kernel\n";
    }
    s += "theorem " + me + "_s : checkSeamsFuel " + me, put4(s, n.box);
    if (n.kind == 'L') s += " = true := seamsFuel_leaf _ _ _ _ _\ntheorem " + me + "_a : AllLeaves (fun T => checkTileG " + rows + " T = true) " + me + " := " + tile(n) + "_ok\n";
    else s += std::string(" = true := seamsFuel_split") + (x ? "X " : "Y ") + a + "_s " + b + "_s " + me + "_st\ntheorem " + me + "_a : AllLeaves (fun T => checkTileG " + rows + " T = true) " + me + " := And.intro " + a + "_a " + b + "_a\n";
  }
  s += "\ntheorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s\ntheorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF\ntheorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG " + rows +
       " T = true :=\n  allLeaves_mem tr n0_a\n\n/-- the chart image tube of this sheet is a `ValidTubeIS4` tube on the (sub-)box -/\ntheorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC " + C.spec +
       " tr) :=\n  sheetTubeC_validTubeIS4 " + C.spec + " tr_box tr_tiles tr_seams\n\nend " + me + "\n\n#print axioms " + me + ".tube_ok\n";
  return s;
}

// ---------------------------------------------------------------- the zero of a tile, foretold from an earlier tile of the tree
static bool newton(const Chart& C, Z* w, double x, double y) {
  for (int r = 0; r < 25; r++) {
    Z f[7];
    LU L;
    values(C, w, x, y, f);
    factor(jacobian(C, w, x, y), L, false);
    for (int i = 0; i < 7; i++) std::swap(f[i], f[L.piv[i]]);
    back(L, f, false);
    double d = 0, s = 0;
    for (int i = 0; i < 7; i++) {
      w[i] = zsub(w[i], f[i]);
      d = std::max(d, fabs(f[i].r) + fabs(f[i].i)), s = std::max(s, fabs(w[i].r) + fabs(w[i].i));
    }
    if (!(s < 1e9)) return false;
    if (d < 1e-14 * (1 + s)) return true;
  }
  return true;
}
static bool foretell(const Chart& C, const std::vector<Tile>& done, const I* box, int kind, Z* w) {
  double x = real(box[0]), y = real(box[2]), best = 1e300, bu = 0, bv = 0;
  const Tile* t = 0;
  for (auto& d : done) {                          // the nearest earlier tile, measured in its own half widths
    double u = (x - real(d.box[0])) / real(d.box[1]), v = (y - real(d.box[2])) / real(d.box[3]), m = std::max(fabs(u), fabs(v));
    if (m <= best) best = m, t = &d, bu = u, bv = v;
  }
  if (!t) return false;
  int steps = best <= 2.5 ? 1 : std::min(200, (int)ceil(best));
  for (int s = 1; s <= steps; s++) {              // near: its polynomials; far: in steps from its zero
    double u = bu * s / steps, v = bv * s / steps;
    if (s == 1) for (int i = 0; i < 7; i++) {
      double p[10] = {1, u, v, u * u, u * v, v * v, u * u * u, u * u * v, u * v * v, v * v * v};
      w[i] = {0, 0};
      for (int m = 0; m < 10; m++) w[i].r += real(t->z[i][m][0]) * p[m], w[i].i += real(t->z[i][m][1]) * p[m];
    }
    if (!newton(C, w, s == steps ? x : real(t->box[0]) + u * real(t->box[1]), s == steps ? y : real(t->box[2]) + v * real(t->box[3]))) return false;
  }
  if (kind == 3) {
    Z v[7];
    for (int i = 0; i < 7; i++) v[i] = {(w[i].r + w[SIG[i]].r) / 2, (w[i].i - w[SIG[i]].i) / 2};
    memcpy(w, v, sizeof v);
  }
  return true;
}
static int step(I p) {                            // the last place of a number in double precision, as a power of two
  U u = p < 0 ? -(U)p : (U)p;
  int b = 0;
  while (u >> b && b < 127) b++;
  return b > 53 ? b - 53 : 0;
}
static bool small(I p) { return p < ((I)1 << 40) && p > -((I)1 << 40); }
