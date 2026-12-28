// table7.h: a table of bytes, kept as a file in which every byte holds seven bits and has its highest bit set, packed with zstd (so it holds no letters by
// chance, and is as short as the plain table). Places and lengths in the index count the bytes of the plain table.
#pragma once
#include <cstdint>
#include <cstdio>
#include <string>
struct Reader7 {                                       // reads forward only: ask for the stretches in the order of their places
    FILE* f; uint64_t at = 0; uint32_t acc = 0; int have = 0; bool good = true; std::string buf; size_t p = 0;
    explicit Reader7(const std::string& path) { std::string q = "zstd -dcq --long=27 '" + path + "'"; f = popen(q.c_str(), "r"); good = f != nullptr; }
    ~Reader7() { if (f) pclose(f); }
    int raw() { if (p == buf.size()) { buf.resize(1 << 16); size_t n = f ? fread(&buf[0], 1, buf.size(), f) : 0; buf.resize(n); p = 0; if (!n) return -1; } return (uint8_t)buf[p++]; }
    int next() { while (have < 8) { int c = raw(); if (c < 128) { good = false; return 0; } acc = acc << 7 | (uint32_t)(c & 127); have += 7; } have -= 8; at++; return (int)(acc >> have & 255); }
    bool get(uint64_t place, uint64_t n, std::string& s) { if (place < at) return false; while (at < place && good) next(); s.resize(n); for (uint64_t i = 0; i < n && good; i++) s[i] = (char)next(); return good; }
};
static bool write7(const std::string& in, const std::string& out) {                                      // the plain table into the form above, not yet packed
    FILE *a = fopen(in.c_str(), "rb"), *b = fopen(out.c_str(), "wb"); if (!a || !b) return false; uint32_t acc = 0; int have = 0, c; while ((c = getc(a)) != EOF) { acc = acc << 8 | (uint32_t)c; have += 8; while (have >= 7) { have -= 7; putc((int)(128 | (acc >> have & 127)), b); } } if (have) putc((int)(128 | (acc << (7 - have) & 127)), b); fclose(a); return fclose(b) == 0;
}
