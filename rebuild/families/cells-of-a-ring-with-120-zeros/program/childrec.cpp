// childrec.cpp: the files P1L.ChildBL.<cell>.<leaf>, and the older files P1L.ChildB.<cell> that hold all leaves of a cell, from their numbers.
//   childrec write DATA OUT MODULE [MODULE ..]   writes OUT/P1L/ChildBL/.../<leaf>.lean ; OUT = "-": prints name and SHA-256 only ; MODULE = "part:3" every file of data/part-003.b7.zst
//   childrec keep NAMES OUT LANES < TEXTS.tar    the other way: takes the texts out of a tar stream whose SHA-256 stands in NAMES, keeps their numbers, and
//                                                writes only what comes back byte for byte (OUT.bin, OUT.tsv: module, place, length, size of the text; OUT.no: names that did not);
//                                                other texts of the list go unchanged into OUT.tar.zst
//   childrec seven OUT.bin OUT.b7                a table in the form of table7.h, to be packed with zstd
// DATA holds index.tsv (module, part, place, length; sorted by part and place) and part-NNN.b7.zst (read with the command zstd). Build: c++ -O2 -std=c++17 -ffp-contract=off -pthread -o childrec childrec.cpp
#include "file.h"
#include "sha256.h"
#include "table7.h"
#include <atomic>
#include <condition_variable>
#include <fstream>
#include <iostream>
#include <memory>
#include <mutex>
#include <queue>
#include <sstream>
#include <sys/stat.h>
#include <thread>
#include <unordered_map>
static const Basis B6(6), B10(10);
static const Basis& basis(const Text& T) { return T.f.d == 6 ? B6 : B10; }
static bool one_file(const std::string& mod) { return mod.compare(0, 12, "P1L.ChildBL.") == 0; }      // the records of one leaf; else those of a whole cell
static void word(std::string& o, uint64_t v, int n) { for (int i = 0; i < n; i++) o += (char)(v >> (8 * i)); }
static uint64_t word(const std::string& s, size_t& p, int n) { uint64_t v = 0; for (int i = 0; i < n && p < s.size(); i++) v |= (uint64_t)(uint8_t)s[p++] << (8 * i); return v; }
static std::string keep(const std::string& mod, const std::string& s) {        // empty: cannot be kept. First byte: 1 degree ten, 2 second form of the head; or 4, then head, blocks
    std::string o, b; if (one_file(mod)) { Text T; if (!read_text(s, &B6, &B10, T) || T.f.rec.size() > 4000 || !packed(T, B6, basis(T), b)) return ""; word(o, (T.f.d == 10 ? 1 : 0) + 2 * T.form, 1); return o + b; }
    std::string head; std::vector<Text> B; if (!read_many(s, mod.substr(11), &B6, &B10, head, B) || B.size() > 4000) return ""; word(o, 4, 1); word(o, head.size(), 2); o += head; word(o, B.size(), 2);
    for (auto& T : B) { if (T.f.rec.size() > 4000 || !packed(T, B6, basis(T), b)) return ""; word(o, T.leaf.size() + (T.f.d == 10 ? 128 : 0), 1); o += T.leaf; word(o, b.size(), 4); o += b; } return o;
}
static std::string back(const std::string& mod, const std::string& b) {
    if (b.empty()) return ""; size_t p = 0; int k = (int)word(b, p, 1); if (k < 4) { Text T; std::string m = mod.substr(12); size_t q = m.rfind('.'); T.cell = m.substr(0, q); T.leaf = m.substr(q + 1); T.f.d = k & 1 ? 10 : 6; T.form = k >> 1; return unpacked(b.substr(1), T, B6, basis(T)) ? write_text(T) : ""; }
    size_t n = word(b, p, 2); std::string head = b.substr(p, n); p += n; std::vector<Text> B(word(b, p, 2)); for (auto& T : B) { T.cell = mod.substr(11); int l = (int)word(b, p, 1); T.f.d = l & 128 ? 10 : 6; T.leaf = b.substr(p, l & 127); p += l & 127; n = word(b, p, 4); if (p + n > b.size() || !unpacked(b.substr(p, n), T, B6, basis(T))) return ""; p += n; } return write_many(head, B);
}
static void out_file(const std::string& dir, const std::string& mod, const std::string& s) { std::string p = dir; size_t a = 0; for (;;) { mkdir(p.c_str(), 0777); size_t e = mod.find('.', a); if (e == std::string::npos) break; p += "/" + mod.substr(a, e - a); a = e + 1; } std::ofstream f(p + "/" + mod.substr(a) + ".lean", std::ios::binary); f << s; }
static int write_mode(int c, char** v) {
    std::string data = v[2], out = v[3]; std::ifstream ix(data + "/index.tsv"); if (!ix) { std::cerr << "no index in " << data << "\n"; return 2; } std::vector<std::string> want(v + 4, v + c); std::string l; int bad = 0; std::unordered_map<std::string, int> W; std::string part; for (auto& w : want) { if (w.compare(0, 5, "part:") == 0) part = w.substr(5); else W[w] = 0; }
    std::unique_ptr<Reader7> f; std::string open; while (std::getline(ix, l)) { std::istringstream q(l); std::string m, p; uint64_t at, n; q >> m >> p >> at >> n; auto i = W.find(m); if (i == W.end() && !(part.size() && std::stoi(part) == std::stoi(p))) continue; if (p != open) { f.reset(new Reader7(data + "/part-" + p + ".b7.zst")); open = p; } std::string b; if (!f->get(at, n, b)) { std::cerr << "the table cannot be read: part " << p << "\n"; return 1; } std::string s = back(m, b); if (s.empty()) { std::cerr << "damaged: " << m << "\n"; bad++; continue; } if (out == "-") std::cout << m << "\t" << sha256(s) << "\n"; else out_file(out, m, s); if (i != W.end()) i->second = 1; }
    for (auto& w : W) if (!w.second) { std::cerr << "not here: " << w.first << "\n"; bad++; } return bad ? 1 : 0;
}
struct Job { std::string mod, sum, text; };
static bool tar_member(FILE* f, const std::string& mod, const std::string& s) {      // one text as a member of a plain tar stream, no owner, no time
    std::string n = mod; for (auto& c : n) if (c == '.') c = '/'; n += ".lean"; if (n.size() > 100) return false; char h[512]; memset(h, 0, 512); memcpy(h, n.data(), n.size()); snprintf(h + 100, 8, "0000644"); snprintf(h + 108, 8, "0000000"); snprintf(h + 116, 8, "0000000"); snprintf(h + 124, 12, "%011llo", (unsigned long long)s.size() & 077777777777ull); snprintf(h + 136, 12, "%011o", 0); memset(h + 148, ' ', 8); h[156] = '0'; memcpy(h + 257, "ustar", 6); memcpy(h + 263, "00", 2); unsigned t = 0; for (int i = 0; i < 512; i++) t += (uint8_t)h[i]; snprintf(h + 148, 8, "%06o", t); h[155] = ' ';
    std::string pad((512 - s.size() % 512) % 512, 0); return fwrite(h, 1, 512, f) == 512 && fwrite(s.data(), 1, s.size(), f) == s.size() && fwrite(pad.data(), 1, pad.size(), f) == pad.size();
}
static int keep_mode(int c, char** v) {
    if (c < 5) return 2; std::unordered_map<std::string, std::string> N; { std::ifstream f(v[2]); std::string m, s; while (f >> m >> s) N[m] = s; } std::string o = v[3]; int P = std::stoi(v[4]); std::ofstream fb(o + ".bin", std::ios::binary), ft(o + ".tsv"), fn(o + ".no"); std::string cmd = "zstd -q -3 -f -o '" + o + ".tar.zst'"; FILE* ft2 = popen(cmd.c_str(), "w"); std::ofstream fl(o + ".texts"); if (!ft2) return 3; long lifted = 0; double liftb = 0; uint64_t at = 0; long good = 0, no = 0, other = 0; double plain = 0; std::queue<Job> Q; size_t held = 0; bool end = false; std::mutex m, mo; std::condition_variable cv, cf; std::vector<std::thread> T;
    for (int i = 0; i < P; i++) T.emplace_back([&] { for (;;) { Job j; { std::unique_lock<std::mutex> g(m); cv.wait(g, [&] { return end || !Q.empty(); }); if (Q.empty()) return; j = std::move(Q.front()); Q.pop(); held -= j.text.size(); } cf.notify_one(); if (sha256(j.text) != j.sum) { std::lock_guard<std::mutex> g(mo); other++; continue; }
            if (!one_file(j.mod) && !(j.mod.compare(0, 11, "P1L.ChildB.") == 0 && j.text.find("\nnoncomputable def c0 :") != std::string::npos)) { std::lock_guard<std::mutex> g(mo); if (tar_member(ft2, j.mod, j.text)) { fl << j.mod << "\t" << j.sum << "\n"; lifted++; liftb += j.text.size(); } else { fn << j.mod << "\n"; no++; } continue; }
            std::string b; bool ok = false; try { b = keep(j.mod, j.text); ok = !b.empty() && back(j.mod, b) == j.text; } catch (const std::exception&) { ok = false; } std::lock_guard<std::mutex> g(mo); if (ok) { fb.write(b.data(), (std::streamsize)b.size()); ft << j.mod << "\t" << at << "\t" << b.size() << "\t" << j.text.size() << "\n"; at += b.size(); good++; plain += j.text.size(); } else { fn << j.mod << "\n"; no++; if (tar_member(ft2, j.mod, j.text)) fl << j.mod << "\t" << j.sum << "\n"; } } });
    std::string longname; char h[512]; std::unordered_map<std::string, bool> done; while (std::cin.read(h, 512)) { if (!h[0]) continue; std::string nm(h, strnlen(h, 100)), px; if (!memcmp(h + 257, "ustar", 5) && h[262] == 0 && h[345]) px = std::string(h + 345, strnlen(h + 345, 155)) + "/"; uint64_t n = 0; if ((uint8_t)h[124] & 0x80) for (int i = 125; i < 136; i++) n = n << 8 | (uint8_t)h[i]; else n = std::stoull(std::string(h + 124, 12), nullptr, 8); std::string s(n, 0); if (n) std::cin.read(&s[0], (std::streamsize)n); uint64_t pad = (512 - n % 512) % 512; if (pad) std::cin.ignore((std::streamsize)pad); char t = h[156];
        if (t == 'L') { longname = s.substr(0, strnlen(s.c_str(), s.size())); continue; } if (t == 'x') { size_t p = s.find(" path="); if (p != std::string::npos) longname = s.substr(p + 6, s.find('\n', p) - p - 6); continue; } if (t == 'g') continue; std::string full = longname.empty() ? px + nm : longname; longname.clear(); if (t != '0' && t != 0) continue;
        size_t p = full.rfind("P1L/"), p7 = full.rfind("P74L/"); if (p == std::string::npos) p = p7; if (p == std::string::npos || (p > 0 && full[p - 1] != '/') || full.size() < 6 || full.compare(full.size() - 5, 5, ".lean")) continue; std::string mod = full.substr(p, full.size() - 5 - p); for (auto& x : mod) if (x == '/') x = '.'; auto i = N.find(mod); if (i == N.end()) continue;
        std::unique_lock<std::mutex> g(m); cf.wait(g, [&] { return held < ((size_t)1 << 30); }); held += s.size(); Q.push({mod, i->second, std::move(s)}); cv.notify_one(); }
    { std::lock_guard<std::mutex> g(m); end = true; } cv.notify_all(); for (auto& t : T) t.join(); { char z[1024]; memset(z, 0, 1024); fwrite(z, 1, 1024, ft2); } int rc = pclose(ft2); fl.close(); std::cout << (rc ? "TAR NOT WRITTEN " : "") << "texts lifted " << lifted << ", " << (uint64_t)liftb << " bytes; kept " << good << " files, " << at << " bytes for " << (uint64_t)plain << " plain; not kept " << no << "; texts with another sum passed over " << other << "\n"; return 0;
}
int main(int c, char** v) { std::ios::sync_with_stdio(false); std::string m = c > 1 ? v[1] : ""; if (m == "write" && c > 4) return write_mode(c, v); if (m == "keep") return keep_mode(c, v); if (m == "seven" && c == 4) return write7(v[2], v[3]) ? 0 : 1; std::cerr << "childrec write DATA OUT MODULE ..\n"; return 2; }
