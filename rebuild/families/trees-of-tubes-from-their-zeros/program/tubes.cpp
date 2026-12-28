// tubes: writes the Lean texts of the trees of tubes from small tables.
//   tubes write OUT [LIST]     the texts, OUT/A/B/C.lean for the module A.B.C
//   tubes sums [LIST]          nothing is written: one line a text, module TAB SHA-256
// LIST: a file with module names, one a line; without it all.  The tables are read from the folder DATA (environment, else data); THREADS says how
// many threads work side by side (else one for each processor).
// Tables: trees.tsv.zst      one line a tree: name, chart, form of the small matrix routines (S with, H without AVX-512), tiles in one data file, kind,
//                            the box, and its cuts from the top (X, Y: halved in x2, in x3, first half before second half; L: a tile)
//         zeros.txt.zst      one line a tile, in the order of trees.tsv: the zero of the tile
//                              Z, M   foretold from the nearest earlier tile of the tree; the numbers are the differences to that, in units of the last place
//                                     (h: half such units, u: units of 2^-80); M: the zero is its own mirror image, seven numbers tell all fourteen
//                              N, n   the same with 0 as the foretold number: the zero itself in units of 2^-80
//         corrections.tsv    tree, tile, number, difference: numbers of the polynomials and matrices that came out of digits below 2^-80, which no text holds
//         small_texts.zst    the short files, each behind one line: module TAB length
#include "tree.h"
#include "sha256.h"
#include <atomic>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <sstream>
#include <sys/stat.h>
#include <thread>
static std::string unpack(const std::string& f) {
  std::string s, c = "zstd -dcq --long=31 '" + f + "'";
  FILE* p = popen(c.c_str(), "r");
  if (!p) return s;
  static char b[1 << 20];
  for (size_t n; (n = fread(b, 1, sizeof b, p)) > 0;) s.append(b, n);
  if (pclose(p) != 0 || s.empty()) fprintf(stderr, "cannot read %s (is zstd there?)\n", f.c_str()), exit(2);
  return s;
}
static I whole(const char*& p) {
  bool neg = *p == '-';
  if (neg) p++;
  U u = 0;
  while (*p >= '0' && *p <= '9') u = u * 10 + (*p++ - '0');
  return neg ? -(I)u : (I)u;
}
struct Fix { int tile, at; I d; };
static std::vector<Tree> trees;
static std::string zeros;
static std::vector<size_t> begin_;                // where the lines of a tree begin
static std::map<std::string, std::vector<Fix>> fixes;
static std::set<std::string> wanted, given;
static std::string out;
static std::mutex door;
static std::atomic<long> files{0};
static void give(const std::string& mod, const std::string& text) {
  if (!wanted.empty()) {
    if (!wanted.count(mod)) return;
    std::lock_guard<std::mutex> g(door);
    given.insert(mod);
  }
  files++;
  if (out.empty()) {
    std::string l = mod + "\t" + sha256(text) + "\n";
    std::lock_guard<std::mutex> g(door);
    fputs(l.c_str(), stdout);
    return;
  }
  std::string f = out + "/" + mod;
  for (size_t i = out.size(); i < f.size(); i++) if (f[i] == '.') f[i] = '/';
  for (size_t i = out.size() + 1; i < f.size(); i++) if (f[i] == '/') mkdir(f.substr(0, i).c_str(), 0777);
  f += ".lean";
  std::ofstream o(f, std::ios::binary);
  o.write(text.data(), text.size());
  o.close();
  if (!o) fprintf(stderr, "cannot write %s\n", f.c_str()), exit(2);
}
static bool wants(const Tree& T, int shards) {
  if (wanted.empty() || wanted.count(T.name + ".Tree")) return true;
  for (int s = 0; s < shards; s++) if (wanted.count(shard(T, s))) return true;
  return false;
}
static void one(size_t t) {
  const Tree& T = trees[t];
  const Chart& C = CHARTS[T.chart];
  int n = (int)std::count(T.shape.begin(), T.shape.end(), 'L'), shards = (n + T.each - 1) / T.each;
  if (!wants(T, shards)) return;
  std::vector<Knot> K;
  std::vector<int> post;
  if (!knots(T, K, post)) fprintf(stderr, "%s: the table is damaged\n", T.name.c_str()), exit(2);
  std::vector<const Knot*> leaf(n);
  for (auto& k : K) if (k.kind == 'L') leaf[k.leaf] = &k;
  std::vector<Tile> done;
  done.reserve(n);
  const char* p = zeros.data() + begin_[t];
  auto fx = fixes.find(T.name);
  for (int k = 0; k < n; k++) {
    Tile D;
    const I* b = leaf[k]->box;
    D.box[0] = (b[0] + b[1]) >> 1, D.box[1] = (b[1] - b[0]) >> 1, D.box[2] = (b[2] + b[3]) >> 1, D.box[3] = (b[3] - b[2]) >> 1, D.kind = T.kind;
    char type = *p++;
    bool mirror = type == 'M' || type == 'n', far = type == 'N' || type == 'n';
    static const int seven[7] = {0, 2, 4, 5, 8, 9, 12};
    Z g[7] = {}, w[7];
    if (!far && !foretell(C, done, D.box, mirror ? 3 : 0, g)) fprintf(stderr, "%s: no start for tile %d\n", T.name.c_str(), k), exit(2);
    I v[14] = {0};
    for (int m = 0; m < (mirror ? 7 : 14); m++) {
      int i = mirror ? seven[m] : m;
      I q = far ? 0 : units(i % 2 ? g[i / 2].i : g[i / 2].r);
      if (small(q)) q = 0;
      int e = step(q);
      p++;
      char u = *p == 'h' || *p == 'u' ? *p++ : ' ';
      I d = whole(p);
      v[i] = q + (u == 'u' ? d : d * ((I)1 << (u == 'h' ? e - 1 : e)));
    }
    if (*p++ != '\n') fprintf(stderr, "%s: the line of tile %d is damaged\n", T.name.c_str(), k), exit(2);
    if (mirror) v[6] = v[4], v[7] = -v[5], v[10] = v[8], v[11] = -v[9];
    for (int i = 0; i < 7; i++) w[i] = {real(v[2 * i]), real(v[2 * i + 1])};
    witness(C, w, D, T.sky);
    if (fx != fixes.end()) for (auto& f : fx->second) if (f.tile == k) (f.at < 140 ? &D.z[0][0][0] + f.at : &D.y[0][0][0][0] + f.at - 140)[0] += f.d;
    if (!radii(C, D, T.sky)) fprintf(stderr, "%s: no radii for tile %d\n", T.name.c_str(), k), exit(2);
    done.push_back(D);
  }
  for (int s = 0; s < shards; s++) give(shard(T, s), dataFile(C, shard(T, s), std::vector<Tile>(done.begin() + s * T.each, done.begin() + std::min(n, (s + 1) * T.each))));
  give(T.name + ".Tree", treeFile(T, K, post));
}
int main(int c, char** a) {
  std::string what = c > 1 ? a[1] : "", list;
  if (what == "write" && c > 2) out = a[2], list = c > 3 ? a[3] : "";
  else if (what == "sums") list = c > 2 ? a[2] : "";
  else return fprintf(stderr, "tubes write OUT [LIST] | tubes sums [LIST]\n"), 1;
  std::string data = getenv("DATA") ? getenv("DATA") : "data", l;
  if (!list.empty()) {
    std::ifstream f(list);
    while (f >> l) wanted.insert(l);
    if (wanted.empty()) return fprintf(stderr, "no names in %s\n", list.c_str()), 1;
  }
  monomials();
  std::istringstream t(unpack(data + "/trees.tsv.zst"));
  zeros = unpack(data + "/zeros.txt.zst");
  size_t at = 0;
  while (std::getline(t, l)) {
    std::istringstream s(l);
    Tree T;
    std::string rows, form, b;
    s >> T.name >> rows >> form >> T.each >> T.kind;
    for (int k = 0; k < 4; k++) {
      s >> b;
      const char* p = b.c_str();
      T.box[k] = whole(p);
    }
    s >> T.shape;
    T.chart = -1, T.sky = form == "S";
    for (int k = 0; k < 8; k++) if (rows == CHARTS[k].rows) T.chart = k;
    if (T.chart < 0 || T.shape.empty() || T.each < 1) return fprintf(stderr, "trees.tsv is damaged at %s\n", T.name.c_str()), 2;
    begin_.push_back(at);
    for (long n = std::count(T.shape.begin(), T.shape.end(), 'L'); n; n--) {
      at = zeros.find('\n', at);
      if (at == std::string::npos) return fprintf(stderr, "zeros.txt is too short\n"), 2;
      at++;
    }
    trees.push_back(T);
  }
  if (at != zeros.size()) return fprintf(stderr, "zeros.txt does not fit trees.tsv\n"), 2;
  std::ifstream f(data + "/corrections.tsv");
  if (!f) return fprintf(stderr, "corrections.tsv is missing\n"), 2;
  std::string b;
  Fix x;
  while (f >> l >> x.tile >> x.at >> b) {
    const char* p = b.c_str();
    x.d = whole(p);
    fixes[l].push_back(x);
  }
  if (!out.empty()) mkdir(out.c_str(), 0777);
  int n = getenv("THREADS") ? atoi(getenv("THREADS")) : (int)std::thread::hardware_concurrency();
  std::atomic<size_t> next{0};
  std::vector<std::thread> h;
  for (int k = 0; k < std::max(1, n); k++) h.emplace_back([&] { for (size_t k; (k = next++) < trees.size();) one(k); });
  for (auto& k : h) k.join();
  std::string s = unpack(data + "/small_texts.zst");
  for (size_t p = 0; p < s.size();) {
    size_t q = s.find('\t', p), e = s.find('\n', q);
    long len = atol(s.c_str() + q + 1);
    give(s.substr(p, q - p), s.substr(e + 1, len));
    p = e + 1 + len;
  }
  fprintf(stderr, "texts: %ld\n", files.load());
  bool all = true;
  for (auto& w : wanted) if (!given.count(w)) fprintf(stderr, "not a module of this folder: %s\n", w.c_str()), all = false;
  return all ? 0 : 1;
}
