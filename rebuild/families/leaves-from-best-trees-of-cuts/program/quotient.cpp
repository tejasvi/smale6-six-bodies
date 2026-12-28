// The quotient of two complex numbers, a + bi over c + di, that the compiled forms B and C of cuts.cpp call by the name __divdc3: Smith's method with fused products. Compilers bring a function of this
// name along, but whether its products are fused depends on how that library was built, and with it the last digits. This one takes its place.
#include <cmath>
extern "C" double _Complex __divdc3(double a, double b, double c, double d) {
  double x, y, q, n; double _Complex r;
  if (std::fabs(c) < std::fabs(d)) { q = c / d; n = std::fma(c, q, d); x = std::fma(a, q, b) / n; y = std::fma(b, q, -a) / n; }
  else { q = d / c; n = std::fma(d, q, c); x = std::fma(b, q, a) / n; y = std::fma(-a, q, b) / n; }
  __real__ r = x; __imag__ r = y; return r;
}
