// sha256.h : SHA-256 of a text, as hexadecimal digits
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <string>
using std::string;
inline string sha256(const string& m) {
  static uint32_t K[64]; static bool rdy = false; if (!rdy) { int n = 0; for (int p = 2; n < 64; p++) { bool q = true; for (int d = 2; d * d <= p; d++) if (p % d == 0) q = false; if (!q) continue; uint64_t r = 0; for (int b = 35; b >= 0; b--) { uint64_t t = r | (uint64_t)1 << b; if ((unsigned __int128)t * t * t <= (unsigned __int128)p << 96) r = t; } K[n++] = (uint32_t)r; } rdy = true; }
  uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}; string s = m; s += (char)0x80; while (s.size() % 64 != 56) s += (char)0; for (int i = 7; i >= 0; i--) s += (char)(((uint64_t)m.size() * 8) >> (8 * i));
  auto R = [](uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
  for (size_t o = 0; o < s.size(); o += 64) { uint32_t w[64]; const unsigned char* p = (const unsigned char*)s.data() + o; for (int i = 0; i < 16; i++) w[i] = p[4 * i] << 24 | p[4 * i + 1] << 16 | p[4 * i + 2] << 8 | p[4 * i + 3]; for (int i = 16; i < 64; i++) w[i] = w[i - 16] + (R(w[i - 15], 7) ^ R(w[i - 15], 18) ^ (w[i - 15] >> 3)) + w[i - 7] + (R(w[i - 2], 17) ^ R(w[i - 2], 19) ^ (w[i - 2] >> 10));
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], k = h[7]; for (int i = 0; i < 64; i++) { uint32_t t = k + (R(e, 6) ^ R(e, 11) ^ R(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i], u = (R(a, 2) ^ R(a, 13) ^ R(a, 22)) + ((a & b) ^ (a & c) ^ (b & c)); k = g; g = f; f = e; e = d + t; d = c; c = b; b = a; a = t + u; } h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += k; }
  char b[65]; for (int i = 0; i < 8; i++) snprintf(b + 8 * i, 9, "%08x", h[i]); return string(b, 64);
}
