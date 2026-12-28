// sha256.hpp: SHA-256 written after the standard FIPS 180-4; only the forms --sums and --check use it
#pragma once
#include <cstdint>
#include <cstring>
#include <string>
struct Sha256 { uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  static const uint32_t *K() { static const uint32_t k[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2}; return k; }
  static uint32_t rr(uint32_t x, int n) { return x >> n | x << (32 - n); }
  void block(const unsigned char *p) { const uint32_t *k = K(); uint32_t w[64], a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], q = h[7];
    for (int i = 0; i < 16; i++) w[i] = (uint32_t)p[4 * i] << 24 | (uint32_t)p[4 * i + 1] << 16 | (uint32_t)p[4 * i + 2] << 8 | p[4 * i + 3];
    for (int i = 16; i < 64; i++) { uint32_t s0 = rr(w[i - 15], 7) ^ rr(w[i - 15], 18) ^ w[i - 15] >> 3, s1 = rr(w[i - 2], 17) ^ rr(w[i - 2], 19) ^ w[i - 2] >> 10; w[i] = w[i - 16] + s0 + w[i - 7] + s1; }
    for (int i = 0; i < 64; i++) { uint32_t t1 = q + (rr(e, 6) ^ rr(e, 11) ^ rr(e, 25)) + ((e & f) ^ (~e & g)) + k[i] + w[i], t2 = (rr(a, 2) ^ rr(a, 13) ^ rr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c)); q = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2; }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += q; }
  static std::string hex(const std::string &t) { Sha256 s; size_t n = t.size(), i = 0; for (; i + 64 <= n; i += 64) s.block((const unsigned char *)t.data() + i); unsigned char b[128] = {0}; size_t r = n - i, z = r < 56 ? 64 : 128; if (r) memcpy(b, t.data() + i, r); b[r] = 0x80; uint64_t bits = (uint64_t)n * 8; for (int j = 0; j < 8; j++) b[z - 1 - j] = bits >> (8 * j); s.block(b); if (z == 128) s.block(b + 64);
    static const char *x = "0123456789abcdef"; std::string o; for (int j = 0; j < 8; j++) for (int k = 28; k >= 0; k -= 4) o += x[s.h[j] >> k & 15]; return o; } };
