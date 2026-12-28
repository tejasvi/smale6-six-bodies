// packed.h: a row as one whole number (455 whole numbers of one width, sign in the lowest bit), and a file of rows as a block
#pragma once
#include "codec.h"
typedef std::vector<uint8_t> Bytes;
static bool unpack(const uint8_t* b, size_t len, i128 f[455]) {                        // little end first; false = not of this form
    const int w = b[0]; if (w < 1 || w > 126 || len > (8 + (size_t)w * 455 + 7) / 8) return false; const u128 mk = ((u128)1 << w) - 1;
    for (int k = 0; k < 455; k++) { const size_t p = 8 + (size_t)w * k, q = p >> 3; const int h = p & 7; u128 z = 0; for (int s = 0; s < 16; s++) if (q + s < len) z |= (u128)b[q + s] << (8 * s); z >>= h; if (h && q + 16 < len) z |= (u128)b[q + 16] << (128 - h); z &= mk; f[k] = (z & 1) ? -(i128)((z + 1) >> 1) : (i128)(z >> 1); }
    return true;
}
static void pack(const i128 f[455], Bytes& o) {
    u128 z[455], all = 1; for (int k = 0; k < 455; k++) z[k] = f[k] >= 0 ? (u128)f[k] << 1 : ((u128)(-f[k]) << 1) - 1, all |= z[k]; int w = 0; while (w < 127 && all >> w) w++;
    o.assign((8 + (size_t)w * 455 + 7) / 8 + 17, 0); o[0] = (uint8_t)w; for (int k = 0; k < 455; k++) { const size_t p = 8 + (size_t)w * k, q = p >> 3; const int h = p & 7; const u128 v = z[k] << h; for (int s = 0; s < 16; s++) o[q + s] |= (uint8_t)(v >> (8 * s)); if (h) o[q + 16] |= (uint8_t)(z[k] >> (128 - h)); }
    while (o.size() > 1 && o.back() == 0) o.pop_back();
}
// block: number of rows (2 bytes), flags (1 = all rows symmetric, 2 = the rows stand there as they are), common zero bits of the boxes, then the stream
// lower = that many of the common zero bits stay in: another stream for the same rows
static Bytes write_block(const std::vector<Bytes>& rows, bool sym, long part[8] = nullptr, int lower = 0) {
    const size_t n = rows.size(); Bytes b = {(uint8_t)n, (uint8_t)(n >> 8), (uint8_t)sym, 0}; std::vector<i128> F(455 * n); bool ok = n < 65536; for (size_t i = 0; i < n && ok; i++) ok = unpack(rows[i].data(), rows[i].size(), &F[455 * i]);
    if (ok) {
        int shift = 80; for (size_t i = 0; i < n; i++) for (int k = 0; k < 4; k++) { i128 v = F[455 * i + k]; while (shift && (v & (((i128)1 << shift) - 1))) shift--; } shift = std::max(0, shift - lower); b[3] = (uint8_t)shift;
        State s; s.sym = sym; s.shift = shift; Writer w; for (size_t i = 0; i < n && ok; i++) row(w, s, &F[455 * i]); w.end(); b.insert(b.end(), w.out.begin() + 1, w.out.end()); if (part) for (int k = 0; k < 8; k++) part[k] += s.part[k];
        State t; t.sym = sym; t.shift = shift; Reader r(b.data() + 4, b.data() + b.size()); Bytes o; i128 g[455]; for (size_t i = 0; i < n && ok; i++) { memset(g, 0, sizeof g); row(r, t, g); pack(g, o); ok = o == rows[i]; }
    }
    if (!ok) { b.resize(4); b[2] |= 2; for (const Bytes& r : rows) { b.push_back((uint8_t)r.size()); b.push_back((uint8_t)(r.size() >> 8)); b.push_back((uint8_t)(r.size() >> 16)); b.insert(b.end(), r.begin(), r.end()); } }
    return b;
}
template <class F> static void read_block(const uint8_t* b, size_t len, F each) {
    const size_t n = b[0] | b[1] << 8; Bytes o; if (b[2] & 2) { size_t at = 4; for (size_t i = 0; i < n; i++) { const size_t m = b[at] | b[at + 1] << 8 | (size_t)b[at + 2] << 16; o.assign(b + at + 3, b + at + 3 + m); at += 3 + m; each(o); } return; }
    State t; t.sym = b[2] & 1; t.shift = b[3]; Reader r(b + 4, b + len); i128 g[455]; for (size_t i = 0; i < n; i++) { memset(g, 0, sizeof g); row(r, t, g); pack(g, o); each(o); }
}
