// make_tables ROOT < lines "tree TAB form": the way back, from the texts to the tables.  It reads the texts of whole trees below ROOT, computes every number
// anew and writes the rows on stdout, only for trees whose texts come out the same byte for byte:
//   T name chart form each kind x2lo x2hi x3lo x3hi shape          one line a tree
//   Z ..                                                            one line a tile (see the page of the program)
//   C name tile index value                                        numbers that differ
//   ! ..                                                            what does not fit
#include "tree.h"
#include <iostream>
static std::string readFile(const std::string& f) {
  std::string s;
  FILE* p = fopen(f.c_str(), "rb");
  if (!p) return s;
  fseek(p, 0, SEEK_END);
  s.resize(ftell(p));
  fseek(p, 0, SEEK_SET);
  if (fread(&s[0], 1, s.size(), p) != s.size()) s.clear();
  fclose(p);
  return s;
}
// every whole number that stands behind ":= " between a and b
static void numbers(const char* a, const char* b, std::vector<I>& v) {
  v.clear();
  for (const char* p = a; p + 3 < b; p++) if (p[0] == ':' && p[1] == '=' && p[2] == ' ') {
    p += 3;
    bool neg = *p == '-';
    if (neg) p++;
    if (*p < '0' || *p > '9') { p--; continue; }
    U u = 0;
    while (*p >= '0' && *p <= '9') u = u * 10 + (*p++ - '0');
    v.push_back(neg ? -(I)u : (I)u);
    p--;
  }
}
static bool parseTiles(const std::string& s, std::vector<Tile>& T) {
  T.clear();
  std::vector<I> v;
  size_t at = 0;
  while ((at = s.find("\n{ x2c := ", at)) != std::string::npos) {
    size_t e = s.find("\ntheorem ", at);
    if (e == std::string::npos) return false;
    numbers(s.data() + at, s.data() + e, v);
    if (v.size() != 4 + 147 + 294 + 2 + 7 + 1) return false;
    Tile t;
    size_t k = 0;
    for (int i = 0; i < 4; i++) t.box[i] = v[k++];
    for (int i = 0; i < 7; i++) {
      for (int m = 0; m < 10; m++) t.z[i][m][0] = v[k++], t.z[i][m][1] = v[k++];
      if (v[k++] != 0) return false;
    }
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) for (int m = 0; m < 3; m++) t.y[i][j][m][0] = v[k++], t.y[i][j][m][1] = v[k++];
    t.rCert = v[k++], t.rTube = v[k++];
    for (int i = 0; i < 7; i++) t.sc[i] = v[k++];
    if (v[k] < 0 || v[k] > 9) return false;
    t.kind = (int)v[k];
    T.push_back(t);
    at = e;
  }
  return true;
}
static int chartOf(const std::string& s) {          // from the first test in the text
  size_t p = s.find("checkTileG ");
  if (p == std::string::npos) return -1;
  std::string r = s.substr(p + 11, s.find(' ', p + 11) - p - 11);
  for (int k = 0; k < 8; k++) if (r == CHARTS[k].rows) return k;
  return -1;
}
static I number(const std::string& s, const char* key) {
  size_t p = s.find(key);
  if (p == std::string::npos) return -1;
  p += strlen(key);
  bool neg = s[p] == '-';
  if (neg) p++;
  U u = 0;
  while (s[p] >= '0' && s[p] <= '9') u = u * 10 + (s[p++] - '0');
  return neg ? -(I)u : (I)u;
}
static std::string str(I v) { std::string s; put(s, v); return s; }
int main(int c, char** a) {
  monomials();
  std::string root = a[1], l;
  long whole = 0, bad = 0, tiles = 0, raw = 0, fix = 0;
  while (std::getline(std::cin, l)) {
    Tree T;
    T.name = l.substr(0, l.find('\t')), T.sky = l.back() == 'S';
    std::string dir = T.name, s;
    std::replace(dir.begin(), dir.end(), '.', '/');
    dir = root + "/" + dir + "/";
    s = readFile(dir + "Tree.lean");
    T.chart = chartOf(s);
    if (T.chart < 0) { printf("! %s no tree\n", T.name.c_str()), bad++; continue; }
    static const char* key[4] = {"def xLo : Int := ", "def xHi : Int := ", "def yLo : Int := ", "def yHi : Int := "};
    for (int k = 0; k < 4; k++) T.box[k] = number(s, key[k]);
    std::map<int, char> kind;
    const std::string mark = " : SheetTree := SheetTree.";
    for (size_t p = s.find(mark); p != std::string::npos; p = s.find(mark, p + 1)) {
      size_t q = p;
      while (s[q - 1] >= '0' && s[q - 1] <= '9') q--;
      char k = s[p + mark.size()] == 'l' ? 'L' : s[p + mark.size() + 5];
      kind[atoi(s.c_str() + q)] = k;
    }
    for (auto& k : kind) T.shape += k.second;
    std::vector<Tile> all;
    T.each = 0, T.kind = -1;
    bool ok = true;
    std::vector<std::string> data;
    size_t want = std::count(T.shape.begin(), T.shape.end(), 'L');
    for (int f = 0; all.size() < want && ok; f++) {
      char b[24];
      snprintf(b, sizeof b, "S%03d.lean", f);
      data.push_back(readFile(dir + b));
      std::vector<Tile> t;
      ok = !data.back().empty() && parseTiles(data.back(), t) && !t.empty() && chartOf(data.back()) == T.chart;
      if (ok && !f) T.each = (int)t.size(), T.kind = t[0].kind;
      all.insert(all.end(), t.begin(), t.end());
    }
    std::vector<Knot> K;
    std::vector<int> post;
    if (!ok || all.size() != want || !knots(T, K, post)) { printf("! %s data files do not fit (%zu of %zu)\n", T.name.c_str(), all.size(), want), bad++; continue; }
    if (treeFile(T, K, post) != s) { printf("! %s tree text other\n", T.name.c_str()), bad++; continue; }
    std::string z = "T " + T.name + " " + CHARTS[T.chart].rows + " " + (T.sky ? "S" : "H") + " " + std::to_string(T.each) + " " + std::to_string(T.kind);
    for (int k = 0; k < 4; k++) z += " " + str(T.box[k]);
    z += " " + T.shape + "\n";
    std::vector<const Knot*> leaf(want);
    for (auto& k : K) if (k.kind == 'L') leaf[k.leaf] = &k;
    std::vector<Tile> done;
    std::string cor;
    for (size_t t = 0; t < want && ok; t++) {
      const Tile& D = all[t];
      const I* b = leaf[t]->box;
      I x[4] = {(b[0] + b[1]) >> 1, (b[1] - b[0]) >> 1, (b[2] + b[3]) >> 1, (b[3] - b[2]) >> 1};
      if (memcmp(x, D.box, sizeof x) || D.kind != T.kind) { printf("! %s tile %zu box or kind other\n", T.name.c_str(), t), ok = false; break; }
      I w[14];
      for (int i = 0; i < 14; i++) w[i] = D.z[i / 2][0][i % 2];
      bool mirror = T.kind == 3;
      if (mirror) for (int i = 0; i < 7; i++) if (w[2 * i] != w[2 * SIG[i]] || w[2 * i + 1] != -w[2 * SIG[i] + 1]) mirror = false;
      Z p[7];
      std::string line;
      bool far = !foretell(CHARTS[T.chart], done, x, mirror ? 3 : 0, p);
      static const int seven[7] = {0, 2, 4, 5, 8, 9, 12};
      int n = mirror ? 7 : 14;
      if (!far) for (int i = 0; i < 14; i++) if (fabs((i % 2 ? p[i / 2].i : p[i / 2].r) - real(w[i])) > 1e-6) far = true;
      for (int k = 0; k < n; k++) {
        int i = mirror ? seven[k] : k;
        I q = far ? 0 : units(i % 2 ? p[i / 2].i : p[i / 2].r), d;
        if (small(q)) q = 0;
        int e = step(q);
        d = w[i] - q;
        if (k) line += " ";
        if (d % ((I)1 << e) == 0) line += str(d / ((I)1 << e));
        else if (d % ((I)1 << (e - 1)) == 0) line += "h" + str(d / ((I)1 << (e - 1)));
        else line += "u" + str(d);
      }
      z += std::string(far ? mirror ? "n " : "N " : mirror ? "M " : "Z ") + line + "\n";
      raw += far;
      Tile G = D;
      Z g[7];
      for (int i = 0; i < 7; i++) g[i] = {real(w[2 * i]), real(w[2 * i + 1])};
      witness(CHARTS[T.chart], g, G, T.sky);
      const I *u = &G.z[0][0][0], *v = &D.z[0][0][0];
      for (int i = 0; i < 140; i++) if (u[i] != v[i]) cor += "C " + T.name + " " + std::to_string(t) + " " + std::to_string(i) + " " + str(v[i] - u[i]) + "\n", fix++;
      u = &G.y[0][0][0][0], v = &D.y[0][0][0][0];
      for (int i = 0; i < 294; i++) if (u[i] != v[i]) cor += "C " + T.name + " " + std::to_string(t) + " " + std::to_string(140 + i) + " " + str(v[i] - u[i]) + "\n", fix++;
      G = D;
      if (!radii(CHARTS[T.chart], G, T.sky) || G.rCert != D.rCert || G.rTube != D.rTube || memcmp(G.sc, D.sc, sizeof G.sc)) { printf("! %s tile %zu radii other\n", T.name.c_str(), t), ok = false; }
      done.push_back(D);
    }
    for (size_t f = 0; f < data.size() && ok; f++) if (dataFile(CHARTS[T.chart], shard(T, (int)f), std::vector<Tile>(all.begin() + f * T.each, all.begin() + std::min(all.size(), (f + 1) * T.each))) != data[f]) printf("! %s data file %zu other\n", T.name.c_str(), f), ok = false;
    if (!ok) { bad++; continue; }
    fputs(z.c_str(), stdout), fputs(cor.c_str(), stdout);
    whole++, tiles += want;
  }
  fprintf(stderr, "trees whole %ld, not %ld, tiles %ld, zeros written out %ld, corrections %ld\n", whole, bad, tiles, raw, fix);
}
