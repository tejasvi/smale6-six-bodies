// kill.h : files that hold the centre polynomials of a tube as whole numbers in decimal digits
#pragma once
#include "write.h"

// a polynomial as one number: twice the size of a coefficient, plus one when it is negative, wd bits each, in this
// order of the monomials: 1, x, y, z, then by degree, first exponent falling, second falling
struct Order6 {
  int ix[84];

  Order6() {
    tm_init();
    int n = 0;
    for (int d = 0; d <= 6; d++)
      for (int a = d; a >= 0; a--)
        for (int b = d - a; b >= 0; b--) ix[n++] = ixm[a][b][d - a - b];
  }
};

inline int bits(U128 v) {
  int n = 0;
  while (v) {
    v >>= 1;
    n++;
  }
  return n;
}

inline string onenumber(const I128* c, int wd, const Order6& O) {
  vector<uint32_t> w((84 * wd + 31) / 32 + 6, 0);
  for (int i = 0; i < 84; i++) {
    I128 v = c[O.ix[i]];
    U128 f = 2 * AB(v) + (v < 0);
    int p = wd * i;
    for (int k = 0; k < 5; k++) {
      int s = p % 32 - 0;
      U128 part = k == 0 ? f << s : (s ? (f >> (32 * k - s)) : (k < 4 ? f >> (32 * k) : 0));
      w[p / 32 + k] |= (uint32_t)part;
    }
  }
  size_t n = w.size();
  while (n && !w[n - 1]) n--;
  if (!n) return "0";
  vector<uint32_t> d;
  while (n) {
    uint64_t r = 0;
    for (size_t i = n; i-- > 0;) {
      uint64_t x = r << 32 | w[i];
      w[i] = x / 1000000000u;
      r = x % 1000000000u;
    }
    d.push_back(r);
    while (n && !w[n - 1]) n--;
  }
  string s;
  char b[12];
  snprintf(b, 12, "%u", d.back());
  s = b;
  for (size_t i = d.size() - 1; i-- > 0;) {
    snprintf(b, 12, "%09u", d[i]);
    s += b;
  }
  return s;
}

inline string centre_list(const Tube& T, int& wd) {
  static const Order6 O;
  int m = 0;
  for (int j = 0; j < 8; j++)
    for (int i = 0; i < 84; i++) m = std::max({m, bits(AB(T.X[j].r.c[i])), bits(AB(T.X[j].i.c[i]))});
  wd = (std::max(2, m + 1) + 7) / 8 * 8;
  string s = "[";
  for (int j = 0; j < 8; j++)
    s += string(j ? ", (" : "(") + onenumber(T.X[j].r.c, wd, O) + ", " + onenumber(T.X[j].i.c, wd, O) + ")";
  return s + "]";
}
