// text.h: the text of a data file from the numbers of its tiles
#include "tile.h"
static void put(std::string& s, I v) {
  char b[48];
  int n = 48;
  bool neg = v < 0;
  U u = neg ? -(U)v : (U)v;
  if (!u) b[--n] = '0';
  while (u) {
    U q = u / 1000000000000000000ull;
    uint64_t r = (uint64_t)(u - q * 1000000000000000000ull);
    for (int k = 0; k < 18 && (q || r); k++) b[--n] = '0' + r % 10, r /= 10;
    u = q;
  }
  if (neg) b[--n] = '-';
  s.append(b + n, 48 - n);
}
static void putC(std::string& s, const I* c) {
  s += "{ re := ", put(s, c[0]), s += ", im := ", put(s, c[1]), s += " }";
}
static void putTile(std::string& s, const Tile& T) {
  static const char* nm[4] = {"{ x2c := ", ", hw2 := ", ", x3c := ", ", hw3 := "};
  for (int k = 0; k < 4; k++) s += nm[k], put(s, T.box[k]);
  s += ",\n  zCub := { ";
  for (int i = 0; i < 7; i++) {
    s += i ? ", z" : "z", s += '0' + i, s += " := { ";
    for (int m = 0; m < 10; m++) s += "a", s += '0' + m, s += " := ", putC(s, T.z[i][m]), s += ", ";
    s += "e := 0 }";
  }
  s += " },\n  ";
  for (int i = 0; i < 7; i++) {
    s += i ? ", Y" : "Y", s += '0' + i, s += " := { ";
    for (int j = 0; j < 7; j++) {
      s += j ? ", r" : "r", s += '0' + j, s += " := { ";
      for (int m = 0; m < 3; m++) s += m ? ", a" : "a", s += '0' + m, s += " := ", putC(s, T.y[i][j][m]);
      s += " }";
    }
    s += " }";
  }
  s += ",\n  rCert := ", put(s, T.rCert), s += ", rTube := ", put(s, T.rTube), s += ",\n  ";
  for (int i = 0; i < 7; i++) s += "sc", s += '0' + i, s += " := ", put(s, T.sc[i]), s += ", ";
  s += "killKind := ", s += '0' + T.kind, s += " }\n";
}
static std::string dataFile(const Chart& C, const std::string& mod, const std::vector<Tile>& T) {
  std::string s = std::string("import ") + C.lib + "\n\nset_option autoImplicit false\nset_option Elab.async false\n\nnamespace " + mod + "\nopen HpureTM3ProtoV3 HpureTM5ResV2 CTK.CheckV1 " + C.lib + "\n\n";
  s.reserve(17000 * T.size() + 400);
  for (size_t k = 0; k < T.size(); k++) {
    std::string t = "t" + std::to_string(k);
    s += "noncomputable def " + t + " : TileCert :=\n";
    putTile(s, T[k]);
    s += "theorem " + t + "_ok : checkTileG " + C.rows + " " + t + " = true := by decide +kernel\n\n";
  }
  return s + "end " + mod + "\n";
}
