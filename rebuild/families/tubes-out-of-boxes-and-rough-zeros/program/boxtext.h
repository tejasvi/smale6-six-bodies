// boxtext.h : the corners of a box as they stand in the comments.  The numbers are whole multiples of 2^-64.
#pragma once
#include "tubes.h"
#include <charconv>

inline string nstr(I128 v, int n) {  // n digits, as the function nstr of mpmath writes them
  if (!v) return "0.0";
  string sg = v < 0 ? "-" : "", d;
  U128 u = v < 0 ? -(U128)v : (U128)v;
  uint64_t I = (uint64_t)(u >> 64), f = (uint64_t)u;
  int ex;
  if (I) {
    d = std::to_string(I);
    ex = (int)d.size() - 1;
  } else ex = -1;
  bool lead = !I;
  for (int k = 0; k < 64 && (int)d.size() < n + 3; k++) {
    U128 x = (U128)f * 10;
    int c = (int)(x >> 64);
    f = (uint64_t)x;
    if (lead && !c) {
      ex--;
      continue;
    }
    lead = false;
    d += char('0' + c);
  }
  if ((int)d.size() > n && d[n] >= '5') {
    d = d.substr(0, n);
    int i = n - 1;
    while (i >= 0 && d[i] == '9') i--;
    if (i >= 0) d = d.substr(0, i) + char(d[i] + 1) + string(n - i - 1, '0');
    else {
      d = "1" + string(n - 1, '0');
      ex++;
    }
  } else d = d.substr(0, n);
  int split = 1, e = ex;
  if (std::min(-(n / 3), -5) < ex && ex < n) {
    if (ex < 0) d = string(-ex, '0') + d;
    else {
      split = ex + 1;
      if (split > (int)d.size()) d += string(split - d.size(), '0');
    }
    e = 0;
  }
  string s = d.substr(0, split) + "." + d.substr(split);
  while (s.back() == '0') s.pop_back();
  if (s.back() == '.') s += "0";
  return sg + s + (e ? "e" + string(e > 0 ? "+" : "") + std::to_string(e) : "");
}

inline string rstr(I128 v) {  // the shortest decimals of the nearest double, as Python writes it
  double x = (double)v / 18446744073709551616.;
  if (x == 0) return "0.0";
  char b[64];
  auto r = std::to_chars(b, b + 64, x, std::chars_format::scientific);
  string s(b, r.ptr), sg;
  if (s[0] == '-') {
    sg = "-";
    s = s.substr(1);
  }
  size_t p = s.find('e');
  int e = atoi(s.c_str() + p + 1);
  string d;
  for (char c : s.substr(0, p))
    if (c != '.') d += c;
  if (e < -4 || e >= 16) {
    char q[16];
    snprintf(q, 16, "e%c%02d", e < 0 ? '-' : '+', abs(e));
    return sg + d.substr(0, 1) + (d.size() > 1 ? "." + d.substr(1) : "") + q;
  }
  if (e < 0) return sg + "0." + string(-e - 1, '0') + d;
  if ((int)d.size() <= e + 1) return sg + d + string(e + 1 - d.size(), '0') + ".0";
  return sg + d.substr(0, e + 1) + "." + d.substr(e + 1);
}

// centre and half width come from the corners by  c = (lo + hi) / 2 (to the even number), w = (hi - lo) / 2 (up) + 1;
// the digit says which corners: 0 both, 1 lo + 1, 2 hi - 1
inline void corners(I128 c, I128 w, char z, I128& lo, I128& hi) {
  lo = c - (w - 1) + (z == '1');
  hi = c + (w - 1) - (z == '2');
}

// @n @r @c @m : [['lo', 'hi'], ..] with 25 digits, as doubles, with 20 digits cut to 12 characters, with 20 digits;  @f
// : lo, hi, .. as doubles
inline string boxtext(char f, const I128* pc, const I128* h, const char* z) {
  string o = f == 'f' ? "" : "[";
  for (int i = 0; i < 3; i++) {
    I128 v[2];
    corners(pc[i], h[i], z[i], v[0], v[1]);
    string s[2];
    for (int k = 0; k < 2; k++)
      s[k] = f == 'n'   ? nstr(v[k], 25)
             : f == 'm' ? nstr(v[k], 20)
             : f == 'c' ? nstr(v[k], 20).substr(0, 12)
                        : rstr(v[k]);
    if (f == 'f') o += (i ? ", " : "") + s[0] + ", " + s[1];
    else o += string(i ? ", " : "") + "['" + s[0] + "', '" + s[1] + "']";
  }
  return f == 'f' ? o : o + "]";
}

// replaces @n010 and the like
inline string boxfill(string s, const I128* pc, const I128* h) {
  size_t p = s.find('@');
  while (p != string::npos) {
    if (p + 4 < s.size() && strchr("nrcmf", s[p + 1]) && isdigit((unsigned char)s[p + 2])) {
      string t = boxtext(s[p + 1], pc, h, s.c_str() + p + 2);
      s = s.substr(0, p) + t + s.substr(p + 5);
      p += t.size();
    } else p++;
    p = s.find('@', p);
  }
  return s;
}
