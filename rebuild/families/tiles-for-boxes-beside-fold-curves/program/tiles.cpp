// tiles.cpp: writes the Lean files K4P2F.<piece>.S<n> (up to 600 packed tile certificates each) out of the blocks in data/.
//   tiles DATA one MODULE OUT          the text of MODULE to OUT/<path>.lean ("-" = to the standard output)
//   tiles DATA all OUT N               all texts (about 190 GB), N at a time
//   tiles DATA sums N [PART OF]        computes every text (or every OF-th, beginning with PART) and prints module TAB SHA-256; nothing is stored
// DATA/index.tsv: module, form of the text (P plain, Q with the faster check; 0 = tileOk false, 1 = tileOk true; a = one more line, #print axioms, at the end), tiles, data file, place and length in the unpacked data file
#include <cstdio>
#include <cstdlib>
#include <string>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#include "packed.h"
struct Sha { uint32_t h[8]; uint8_t b[64]; u64 n; };
static const uint32_t SK[64] = {0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static void sha_block(uint32_t* h, const uint8_t* p) {
    uint32_t w[64], s[8]; for (int i = 0; i < 16; i++) w[i] = (uint32_t)p[4 * i] << 24 | p[4 * i + 1] << 16 | p[4 * i + 2] << 8 | p[4 * i + 3]; const auto r = [](uint32_t x, int n) { return x >> n | x << (32 - n); };
    for (int i = 16; i < 64; i++) w[i] = w[i - 16] + (r(w[i - 15], 7) ^ r(w[i - 15], 18) ^ w[i - 15] >> 3) + w[i - 7] + (r(w[i - 2], 17) ^ r(w[i - 2], 19) ^ w[i - 2] >> 10); memcpy(s, h, 32);
    for (int i = 0; i < 64; i++) { const uint32_t t = s[7] + (r(s[4], 6) ^ r(s[4], 11) ^ r(s[4], 25)) + ((s[4] & s[5]) ^ (~s[4] & s[6])) + SK[i] + w[i], u = (r(s[0], 2) ^ r(s[0], 13) ^ r(s[0], 22)) + ((s[0] & s[1]) ^ (s[0] & s[2]) ^ (s[1] & s[2])); s[7] = s[6]; s[6] = s[5]; s[5] = s[4]; s[4] = s[3] + t; s[3] = s[2]; s[2] = s[1]; s[1] = s[0]; s[0] = t + u; }
    for (int i = 0; i < 8; i++) h[i] += s[i];
}
static std::string sha256(const std::string& t) {
    uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19}; const uint8_t* p = (const uint8_t*)t.data(); size_t n = t.size(), i = 0; for (; i + 64 <= n; i += 64) sha_block(h, p + i);
    uint8_t e[128] = {0}; const size_t r = n - i, m = r < 56 ? 64 : 128; memcpy(e, p + i, r); e[r] = 0x80; for (int k = 0; k < 8; k++) e[m - 1 - k] = (uint8_t)((u64)n * 8 >> (8 * k)); for (size_t k = 0; k < m; k += 64) sha_block(h, e + k); char o[65]; for (int k = 0; k < 8; k++) snprintf(o + 8 * k, 9, "%08x", h[k]); return o;
}
struct Entry { std::string name, form; int rows, file; long at, len; };
static std::string lean(const std::string& name, const std::string& form, const Bytes& block) {
    const bool fast = form[0] == 'Q'; const std::string flag = form[1] == '1' ? "true" : "false"; std::string t; t.reserve(6500000); int n = 0; static const char* X = "0123456789abcdef";
    t += fast ? "import K4P2S.FastChkV1\n" : ""; t += "import HpG354L.PackV3\n\nset_option Elab.async false\n\nnamespace " + name + "\nopen HpG354L.PackV1 HpG354L.PackV3\n\nnoncomputable def D : List Nat := [";
    read_block(block.data(), block.size(), [&](const Bytes& o) { t += n++ ? ",\n  0x" : "0x"; size_t k = o.size(); if (o[k - 1] < 16) t += X[o[--k]]; while (k) k--, t += X[o[k] >> 4], t += X[o[k] & 15]; }); t += "]\n\n";
    for (int k = 0; k < n; k++) { const std::string s = std::to_string(k); t += "theorem c" + s + " : tileOkK " + flag + " (nthD D " + s + ") = true := " + (fast ? "K4P2S.FastChk.tile_ok (by decide +kernel)\n" : "by decide +kernel\n"); }
    t += "theorem e : (D.drop " + std::to_string(n) + ").all (tileOk " + flag + ") = true := by decide +kernel\nset_option maxRecDepth 100000 in\ntheorem ok : D.all (tileOk " + flag + ") = true :=\n  "; for (int k = 0; k < n; k++) { const std::string s = std::to_string(k); t += "all_stepK (D := D) (k := " + s + ") c" + s + " ("; }
    t += "e"; t.append(n, ')'); t += "\n\nend " + name + "\n"; if (form.size() > 2) t += "#print axioms " + name + ".ok\n"; return t;
}
static Bytes data_file(const std::string& dir, int no) {                                // DATA/blocks_NN.zst, unpacked by the program zstd
    char f[32]; snprintf(f, sizeof f, "/blocks_%02d.zst", no); const std::string path = dir + f; int p[2]; if (pipe(p)) exit(3); const pid_t k = fork(); if (k == 0) { dup2(p[1], 1); close(p[0]); close(p[1]); execlp("zstd", "zstd", "-dcq", path.c_str(), (char*)nullptr); _exit(127); }
    close(p[1]); Bytes b; b.reserve(50000000); static uint8_t t[1 << 16]; ssize_t n; while ((n = read(p[0], t, sizeof t)) > 0) b.insert(b.end(), t, t + n); close(p[0]); int s = 1; waitpid(k, &s, 0); if (s) { fprintf(stderr, "cannot unpack %s (is the program zstd there?)\n", path.c_str()); exit(3); } return b;
}
static std::string text_of(const Bytes& data, const Entry& e) { if (e.at < 0 || e.len < 4 || (size_t)(e.at + e.len) > data.size()) { fprintf(stderr, "%s: outside its data file\n", e.name.c_str()); exit(3); } return lean(e.name, e.form, Bytes(data.begin() + e.at, data.begin() + e.at + e.len)); }
static void put(const std::string& out, const std::string& name, const std::string& t) {
    if (out == "-") { fwrite(t.data(), 1, t.size(), stdout); return; } std::string p = out + "/"; mkdir(out.c_str(), 0777); for (char c : name) { if (c == '.') { mkdir(p.c_str(), 0777); p += '/'; } else p += c; } p += ".lean"; FILE* f = fopen(p.c_str(), "wb"); if (!f || fwrite(t.data(), 1, t.size(), f) != t.size() || fclose(f)) { fprintf(stderr, "cannot write %s\n", p.c_str()); exit(4); }
}
int main(int c, char** v) {
    if (c < 4) { fprintf(stderr, "tiles DATA one MODULE OUT | tiles DATA all OUT N | tiles DATA sums N [PART OF]\n"); return 2; }
    const std::string dir = v[1], what = v[2]; std::vector<Entry> E; FILE* f = fopen((dir + "/index.tsv").c_str(), "r"); if (!f) { fprintf(stderr, "no %s/index.tsv\n", v[1]); return 2; } char name[300], form[8]; Entry e; while (fscanf(f, "%299s %7s %d %d %ld %ld", name, form, &e.rows, &e.file, &e.at, &e.len) == 6) { e.name = name; e.form = form; E.push_back(e); } fclose(f);
    if (what == "one") { for (const Entry& q : E) if (q.name == v[3]) { put(c > 4 ? v[4] : "-", q.name, text_of(data_file(dir, q.file), q)); return 0; } fprintf(stderr, "no such module here: %s\n", v[3]); return 1; }
    const bool sums = what == "sums"; const int lanes = std::max(1, atoi(sums ? v[3] : c > 4 ? v[4] : "1")), part = sums && c > 5 ? atoi(v[4]) : 0, of = sums && c > 5 ? atoi(v[5]) : 1; int bad = 0, last = 0; for (const Entry& q : E) last = std::max(last, q.file);
    for (int no = 0; no <= last; no++) {
        const Bytes data = data_file(dir, no); std::vector<const Entry*> todo; for (size_t i = 0; i < E.size(); i++) if (E[i].file == no && (int)(i % of) == part) todo.push_back(&E[i]);
        for (int k = 0; k < lanes; k++) if (fork() == 0) { for (size_t i = k; i < todo.size(); i += lanes) { const std::string t = text_of(data, *todo[i]); if (sums) { const std::string o = todo[i]->name + "\t" + sha256(t) + "\n"; if (write(1, o.data(), o.size()) != (ssize_t)o.size()) _exit(5); } else put(v[3], todo[i]->name, t); } _exit(0); }
        for (int k = 0; k < lanes; k++) { int s; wait(&s); if (s) bad = 1; }
    }
    if (bad) fprintf(stderr, "a part ended with a fault\n"); return bad;
}
