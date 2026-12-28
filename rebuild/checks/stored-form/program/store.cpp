// store.cpp: writes a compiled Lean file (.olean, Lean 4.35, format 2) once more, in the form in which the files of this proof are kept.
// The published SHA-256 sums of the compiled files are the sums of this form. Lean itself never writes it.
//
//   g++ -O2 -std=c++17 -pthread -o store store.cpp
//   ./store FRESH.olean ADDRESS OUT.olean     writes the kept form to OUT.olean and prints its SHA-256
//   ./store --sum FRESH.olean ADDRESS         prints the SHA-256 only, writes nothing
//   ./store --list TABLE [THREADS]            TABLE has one line a file: name TAB file TAB address; the answers come in the same order:
//                                             name TAB SHA-256 of the file as it is TAB SHA-256 of its kept form   (or, in place of the last one: NOT STORED and the reason)
//   ./store --address KEPT.olean              prints the load address that stands in the head of a file
// ADDRESS is hexadecimal, as in the published table; it cannot be computed from the file.
//
// WHY THERE IS SUCH A FORM. Lean maps a compiled file into memory at the address that stands in its head, and it computes this address from the name of the module. Among millions of files many of these address
// ranges overlap, and then Lean has to copy the file into memory and to move every pointer in it. So each file of this proof got an address range of its own, and the parts of a file that an import reads were put together.
//
// WHAT CHANGES, and nothing else does:
//   1. the load address (bytes 80 to 87 of the file) and with it every pointer;
//   2. the order of the objects: first the root and all that an import reads (imports, names, heads of the declarations, tables), then the rest; inside of both groups the order in which Lean wrote them;
//   3. the data of Lean's code generator are left out: the tables Lean.IR.* and Lean.Compiler.*, declMapExt, Lean.regularInitAttr, and the names of helper functions such as f._boxed.
//      A file with code that runs when it is imported (a parser, a tactic, an attribute, ..) keeps them.
// Every declaration keeps its name, its statement, its value and its proof, object by object.
//
// A fault of this program can make a right file look different; it cannot make a wrong file look right, because the sum that comes out is compared with the published one.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
static inline u64 rd(const u8* p) { u64 x; memcpy(&x, p, 8); return x; }
static inline void wr(u8* p, u64 x) { memcpy(p, &x, 8); }
static const size_t HEAD = 96;                                   // the head of the file; the address stands at 80, the pointer to the root at 88
struct Fail { std::string why; };

// ---- SHA-256
static const u32 K[64] = {0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static inline u32 ror(u32 x, int k) { return (x >> k) | (x << (32 - k)); }
static void blocks(u32* h, const u8* d, size_t n) {
  for (; n--; d += 64) {
    u32 w[64], v[8];
    for (int i = 0; i < 16; i++) w[i] = ((u32)d[4*i] << 24) | ((u32)d[4*i+1] << 16) | ((u32)d[4*i+2] << 8) | d[4*i+3];
    for (int i = 16; i < 64; i++) { u32 a = w[i-15], b = w[i-2]; w[i] = w[i-16] + (ror(a,7) ^ ror(a,18) ^ (a >> 3)) + w[i-7] + (ror(b,17) ^ ror(b,19) ^ (b >> 10)); }
    memcpy(v, h, 32);
    for (int i = 0; i < 64; i++) {
      u32 t = v[7] + (ror(v[4],6) ^ ror(v[4],11) ^ ror(v[4],25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + K[i] + w[i], m = (ror(v[0],2) ^ ror(v[0],13) ^ ror(v[0],22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
      v[7] = v[6]; v[6] = v[5]; v[5] = v[4]; v[4] = v[3] + t; v[3] = v[2]; v[2] = v[1]; v[1] = v[0]; v[0] = t + m;
    }
    for (int i = 0; i < 8; i++) h[i] += v[i];
  }
}
static std::string sha256(const std::vector<u8>& b) {
  u32 h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19}; size_t n = b.size(), r = n % 64;
  blocks(h, b.data(), n / 64); u8 e[128] = {0}; memcpy(e, b.data() + n - r, r); e[r] = 0x80; size_t z = r + 9 <= 64 ? 64 : 128; u64 bits = (u64)n * 8;
  for (int i = 0; i < 8; i++) e[z-1-i] = (u8)(bits >> (8*i));
  blocks(h, e, z / 64); char s[65]; for (int i = 0; i < 8; i++) snprintf(s + 8*i, 9, "%08x", h[i]); return s;
}

// ---- the objects of a compiled file. Head of an object: 4 bytes 0, 2 bytes size (constructors), 1 byte number of parts, 1 byte kind
static size_t sizeAt(const u8* p, size_t left) {                 // bytes of the object at p
  auto need = [&](size_t k) { if (left < k) throw Fail{"the file ends inside of an object"}; };
  need(8); u32 zero; memcpy(&zero, p, 4); if (zero) throw Fail{"an object with a counter"};
  int kind = p[7]; size_t s;
  if (kind <= 244) { uint16_t c; memcpy(&c, p + 4, 2); s = c; if (s < 8 || (s & 7) || 8 + 8u * (u32)p[6] > s) throw Fail{"the shape of a constructor"}; }
  else if (kind == 246) { need(24); u64 n = rd(p + 8), c = rd(p + 16); if (c != n || n > (left - 24) / 8) throw Fail{"the shape of an array"}; s = 24 + 8 * n; }
  else if (kind == 248) { need(24); u64 n = rd(p + 8), c = rd(p + 16); if (c < n || c > left) throw Fail{"the shape of an array of scalars"}; s = (24 + c * p[6] + 7) & ~(size_t)7; }
  else if (kind == 249) { need(32); u64 n = rd(p + 8), c = rd(p + 16); if (c < n || c > left) throw Fail{"the shape of a string"}; s = (32 + c + 7) & ~(size_t)7; }
  else if (kind == 250) { need(24); int z; memcpy(&z, p + 12, 4); s = 24 + 8 * (size_t)(z < 0 ? -(long)z : z); }
  else if (kind == 251 || kind == 252) s = 24;
  else if (kind == 253) s = 16;
  else throw Fail{"an object of an unknown kind"};
  need(s); return s;
}
template <class F> static void parts(const u8* p, F f) {         // f(d) for every place d in the object at which a pointer or a small number stands
  int kind = p[7];
  if (kind <= 244) for (int i = 0; i < p[6]; i++) f((size_t)(8 + 8 * i));
  else if (kind == 246) { u64 n = rd(p + 8); for (u64 i = 0; i < n; i++) f((size_t)(24 + 8 * i)); }
  else if (kind == 251 || kind == 252) { f((size_t)8); f((size_t)16); }
  else if (kind == 253) f((size_t)8);
}
static inline bool isPointer(u64 a) { return a && !(a & 1); }

struct File {
  std::vector<u8> b; u64 base = 0; std::vector<u32> starts; std::vector<u8> mark;   // starts: places of all objects, in words of 8 bytes; mark: 1 = an object begins here, 2 = it stays, 4 = an import reads it
  const u8* at(u64 a) const { return b.data() + (a - base); }
  size_t word(u64 a) const { return (size_t)((a - base) >> 3); }
  bool in(u64 a) const { return a >= base + HEAD && a < base + b.size() && !((a - base) & 7); }
  size_t size(u32 o) const { return sizeAt(b.data() + ((size_t)o << 3), b.size() - ((size_t)o << 3)); }
  std::string name(u64 a) const {                                // a name of Lean as text
    if (!isPointer(a)) return "";
    const u8* n = at(a); std::string s = name(rd(n + 8)); if (!s.empty()) s += '.'; u64 q = rd(n + 16);
    if (n[7] == 1) { const u8* t = at(q); u64 l = rd(t + 8); return s + std::string((const char*)t + 32, l ? l - 1 : 0); }
    return s + std::to_string(q >> 1);
  }
  void read(const std::string& path) {
    FILE* f = fopen(path.c_str(), "rb"); if (!f) throw Fail{"the file is not there"};
    fseek(f, 0, SEEK_END); long n = ftell(f); rewind(f); b.resize(n > 0 ? n : 0); size_t k = fread(b.data(), 1, b.size(), f); fclose(f); if (k != b.size()) throw Fail{"the file was not read to its end"};
    if (b.size() < HEAD + 56 || memcmp(b.data(), "olean", 5) || b[5] != 2) throw Fail{"not a compiled file of Lean 4.35 (format 2)"};
    if (b.size() & 7) throw Fail{"the size of the file"};
    base = rd(b.data() + 80);
  }
  void walk() {                                                  // finds all objects; every pointer has to go to an object that stands before the one that holds it, as Lean writes them
    mark.assign(b.size() / 8 + 1, 0);
    for (size_t o = HEAD; o < b.size();) { size_t s = sizeAt(b.data() + o, b.size() - o); mark[o >> 3] = 1; starts.push_back((u32)(o >> 3)); o += s; }
    for (u32 o : starts) {
      const u8* p = b.data() + ((size_t)o << 3); u64 me = base + ((u64)o << 3);
      parts(p, [&](size_t d) { u64 a = rd(p + d); if (isPointer(a) && (!in(a) || !mark[word(a)] || a >= me)) throw Fail{"the objects do not stand in the order in which Lean writes them (is this file in the kept form already?)"}; });
      if (p[7] == 250 && rd(p + 16) != me + 24) throw Fail{"the shape of a large number"};
    }
  }
};

// ---- what stays
static bool begins(const std::string& s, const char* p) { return !s.compare(0, strlen(p), p); }
static bool runsAtImport(const std::string& table) {             // tables whose entries name code that runs when the file is imported
  static const char* P[] = {"parserExtension","parserAliases","KeyedDecls","ElabAttribute","elabAttribute","macroAttribute","MacroAttribute","metaExt","InitAttr","initAttr","simproc","Simproc","unexpander","Unexpander","delab","Delab",
    "formatter","Formatter","parenthesizer","Parenthesizer","tokenExt","syntaxNodeKind","codeAction","CodeAction","linterSets","builtin","attributeExtension","tacticExt","TacticExt","incremental","aliasExt","implementedByAttr","exportAttr","externAttr"};
  for (const char* p : P) if (table.find(p) != std::string::npos) return true;
  return false;
}
static bool ofTheCodeGenerator(const std::string& t) {
  if (t.size() >= 9 && !t.compare(t.size() - 9, 9, "modPkgExt")) return false;
  return begins(t, "Lean.IR.") || begins(t, "Lean.Compiler.") || begins(t, "_private.Lean.Compiler.") || begins(t, "_private.Lean.IR.") || t == "declMapExt" || t == "Lean.regularInitAttr";
}
static bool helperName(const File& v, u64 a) {                   // names such as f._boxed, f._lam_3
  static const char* P[] = {"_closed","_boxed","_redArg","_lam","_spec","_elam","_cstage","_rarg","_neutral","_init","_regBuiltin"};
  for (; isPointer(a); a = rd(v.at(a) + 8)) { const u8* n = v.at(a); if (n[7] == 1) { const char* t = (const char*)v.at(rd(n + 16)) + 32; if (t[0] == '_') for (const char* s : P) if (!strncmp(t, s, strlen(s))) return true; } }
  return false;
}

static std::vector<u8> store(File& v, u64 address) {
  v.walk();
  // the root: five arrays (imports, names, declarations, further names, tables) and the mark of the module system
  u64 r = rd(v.b.data() + 88); if (!v.in(r)) throw Fail{"no root"}; const u8* R = v.at(r); if (R[7] != 0 || R[6] != 5 || rd(R) >> 32 != (((u64)56) | (5ull << 16))) throw Fail{"the shape of the root"};
  u64 imports = rd(R + 8), names = rd(R + 16), decls = rd(R + 24), further = rd(R + 32), tables = rd(R + 40);
  for (u64 a : {imports, names, decls, further, tables}) if (!isPointer(a) || v.at(a)[7] != 246) throw Fail{"the parts of the root"};
  if (R[48]) throw Fail{"a file of the module system: it is kept as Lean wrote it"};
  const u8* T = v.at(tables); u64 nt = rd(T + 8); std::vector<std::string> title(nt); bool code = false;
  for (u64 i = 0; i < nt; i++) {
    u64 q = rd(T + 24 + 8*i); if (!isPointer(q)) throw Fail{"a table"}; const u8* P = v.at(q); if (P[7] != 0 || P[6] != 2 || !isPointer(rd(P + 16)) || v.at(rd(P + 16))[7] != 246) throw Fail{"the shape of a table"};
    if (rd(v.at(rd(P + 16)) + 8) == 0) continue;
    title[i] = v.name(rd(P + 8)); if (runsAtImport(title[i])) code = true;
  }
  std::vector<u64> keep, extra;                                  // the tables and the further names that stay; empty tables go
  for (u64 i = 0; i < nt; i++) { u64 q = rd(T + 24 + 8*i); if (rd(v.at(rd(v.at(q) + 16)) + 8) && (code || !ofTheCodeGenerator(title[i]))) keep.push_back(q); }
  const u8* X = v.at(further); for (u64 i = 0; i < rd(X + 8); i++) { u64 a = rd(X + 24 + 8*i); if (code || !helperName(v, a)) extra.push_back(a); }
  // which objects stay, and which of them an import reads; an object stands after its parts, so one pass from the end is enough
  std::vector<u8>& mk = v.mark; auto seed = [&](u64 a, u8 f) { if (isPointer(a)) mk[v.word(a)] |= f; };
  seed(imports, 6); seed(names, 6); for (u64 a : extra) seed(a, 6); for (u64 q : keep) { seed(rd(v.at(q) + 8), 6); seed(rd(v.at(q) + 16), 2); } seed(decls, 2);
  for (size_t i = v.starts.size(); i-- > 0;) { size_t o = v.starts[i]; u8 f = mk[o] & 6; if (!f) continue; const u8* p = v.b.data() + (o << 3); parts(p, [&](size_t d) { u64 a = rd(p + d); if (isPointer(a)) mk[v.word(a)] |= f; }); }
  // the new places: root, list of tables, their pairs, further names; then the declarations' heads, the tables, all that an import reads, the rest
  std::vector<u32> place(v.b.size() / 8 + 1, 0); size_t cur = HEAD; auto put = [&](u64 a) { size_t o = v.word(a); if (!place[o]) { place[o] = (u32)(cur >> 3); cur += v.size((u32)o); } };
  size_t root = cur; cur += 56; size_t list = cur; cur += 24 + 8 * keep.size(); size_t pairs = cur; cur += 24 * keep.size(); size_t more = cur; cur += 24 + 8 * extra.size();
  put(decls); { const u8* C = v.at(decls); for (u64 i = 0; i < rd(C + 8); i++) { u64 a = rd(C + 24 + 8*i); if (isPointer(a)) put(a); } } for (u64 q : keep) put(rd(v.at(q) + 16));
  for (u32 o : v.starts) if (mk[o] & 4) put(v.base + ((u64)o << 3));
  for (u32 o : v.starts) if (mk[o] & 2) put(v.base + ((u64)o << 3));
  // write
  std::vector<u8> out(cur, 0); u8* B = out.data(); auto map = [&](u64 a) -> u64 { return isPointer(a) ? address + ((u64)place[v.word(a)] << 3) : a; };
  memcpy(B, v.b.data(), 80); wr(B + 80, address); wr(B + 88, address + root);
  memcpy(B + root, R, 56); wr(B + root + 8, map(imports)); wr(B + root + 16, map(names)); wr(B + root + 24, map(decls)); wr(B + root + 32, address + more); wr(B + root + 40, address + list);
  memcpy(B + list, T, 8); wr(B + list + 8, keep.size()); wr(B + list + 16, keep.size());
  for (size_t i = 0; i < keep.size(); i++) { const u8* P = v.at(keep[i]); size_t a = pairs + 24 * i; wr(B + list + 24 + 8*i, address + a); memcpy(B + a, P, 8); wr(B + a + 8, map(rd(P + 8))); wr(B + a + 16, map(rd(P + 16))); }
  memcpy(B + more, X, 8); wr(B + more + 8, extra.size()); wr(B + more + 16, extra.size()); for (size_t i = 0; i < extra.size(); i++) wr(B + more + 24 + 8*i, map(extra[i]));
  for (u32 o : v.starts) {
    size_t t = place[o]; if (!t) continue; const u8* p = v.b.data() + ((size_t)o << 3); u8* q = B + (t << 3); memcpy(q, p, v.size(o)); parts(p, [&](size_t d) { wr(q + d, map(rd(p + d))); });
    if (p[7] == 250) wr(q + 16, address + (t << 3) + 24);        // a large number points to its own digits
  }
  return out;
}

static u64 hexa(const std::string& s) { char* e = nullptr; u64 a = strtoull(s.c_str(), &e, 16); if (s.empty() || *e || !a || (a & 0xffff)) throw Fail{"the address " + s}; return a; }
int main(int n, char** a) {
  std::string m = n > 1 ? a[1] : "";
  try {
    if (m == "--address" && n == 3) { File v; v.read(a[2]); printf("%lx\n", (unsigned long)v.base); return 0; }
    if (m == "--sum" && n == 4) { File v; v.read(a[2]); printf("%s\n", sha256(store(v, hexa(a[3]))).c_str()); return 0; }
    if (m == "--list" && (n == 3 || n == 4)) {
      struct Row { std::string name, file, address, answer; }; std::vector<Row> R; FILE* f = fopen(a[2], "r"); if (!f) throw Fail{std::string("no table ") + a[2]};
      char* l = nullptr; size_t z = 0; ssize_t k; while ((k = getline(&l, &z, f)) > 0) {
        std::string s(l, l[k-1] == '\n' ? k - 1 : k); if (s.empty() || s[0] == '#') continue; size_t p = s.find('\t'), q = p == std::string::npos ? p : s.find('\t', p + 1); if (q == std::string::npos) throw Fail{"a line without three fields: " + s};
        size_t e = s.find('\t', q + 1); R.push_back({s.substr(0, p), s.substr(p + 1, q - p - 1), s.substr(q + 1, e == std::string::npos ? e : e - q - 1), ""}); }
      free(l); fclose(f); std::atomic<size_t> next{0}, bad{0}; std::vector<std::thread> T; int nt = n == 4 ? std::max(1, atoi(a[3])) : 1;
      for (int t = 0; t < nt; t++) T.emplace_back([&] { for (size_t i; (i = next++) < R.size();) { std::string plain = "-"; try { File v; v.read(R[i].file); plain = sha256(v.b); R[i].answer = plain + "\t" + sha256(store(v, hexa(R[i].address))); } catch (Fail& x) { bad++; R[i].answer = plain + "\tNOT STORED: " + x.why; } } });
      for (auto& t : T) t.join();
      for (Row& r : R) printf("%s\t%s\n", r.name.c_str(), r.answer.c_str());
      return bad ? 1 : 0;
    }
    if (n == 4 && m.compare(0, 2, "--")) {
      File v; v.read(a[1]); std::vector<u8> o = store(v, hexa(a[2])); std::string part = std::string(a[3]) + ".part"; FILE* f = fopen(part.c_str(), "wb"); if (!f) throw Fail{"the new file cannot be written"};
      bool ok = fwrite(o.data(), 1, o.size(), f) == o.size(); if (fclose(f) || !ok || rename(part.c_str(), a[3])) throw Fail{"the new file was not written to its end"};
      printf("%s\n", sha256(o).c_str()); return 0;
    }
  } catch (Fail& x) { fprintf(stderr, "store: %s\n", x.why.c_str()); return 1; }
  fprintf(stderr, "store FRESH.olean ADDRESS OUT.olean | --sum FRESH.olean ADDRESS | --list TABLE [THREADS] | --address KEPT.olean\n"); return 2;
}
