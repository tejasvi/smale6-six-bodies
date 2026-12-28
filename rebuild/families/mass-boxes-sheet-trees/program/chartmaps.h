/* From the six unknowns p2, p3, w2, q12, q13, q23 with m2 w2 + m3 w3 = -1 to the coordinates of the charts. */
static void std_to_chart_acb_c7(acb_t y[6], const acb_t x[6], const acb_t m2, const acb_t m3, slong prec) {
  acb_t t; acb_init(t);
  for (int k = 0; k < 6; k++) acb_set(y[k], x[k]);
  acb_mul(t, m2, x[2], prec); acb_add_si(t, t, 1, prec); acb_neg(t, t); acb_div(y[2], t, m3, prec);
  acb_clear(t);
}
static void chart_to_std_acb_c7(acb_t x[6], const acb_t y[6], const acb_t m2, const acb_t m3, slong prec) {
  acb_t t; acb_init(t);
  for (int k = 0; k < 6; k++) acb_set(x[k], y[k]);
  acb_mul(t, m3, y[2], prec); acb_add_si(t, t, 1, prec); acb_neg(t, t); acb_div(x[2], t, m2, prec);
  acb_clear(t);
}
static void std_to_chart_acb_c8(acb_t y[6], const acb_t x[6], const acb_t m2, const acb_t m3, slong prec) {
  acb_t s; acb_init(s); (void) m2;
  acb_sqrt(s, m3, prec);
  for (int k = 0; k < 6; k++) acb_set(y[k], x[k]);
  acb_div(y[1], x[1], s, prec); acb_div(y[4], x[4], s, prec); acb_div(y[5], x[5], s, prec);
  acb_clear(s);
}
static void chart_to_std_acb_c8(acb_t x[6], const acb_t y[6], const acb_t m2, const acb_t m3, slong prec) {
  acb_t s; acb_init(s); (void) m2;
  acb_sqrt(s, m3, prec);
  for (int k = 0; k < 6; k++) acb_set(x[k], y[k]);
  acb_mul(x[1], y[1], s, prec); acb_mul(x[4], y[4], s, prec); acb_mul(x[5], y[5], s, prec);
  acb_clear(s);
}

static void std_to_chart_acb_c71(acb_t y[6], const acb_t x[6], const acb_t m2, const acb_t m3, slong prec) {
  acb_t t; acb_init(t);
  for (int k = 0; k < 6; k++) acb_set(y[k], x[k]);
  acb_mul(t, m2, x[2], prec); acb_add_si(t, t, 1, prec); acb_neg(t, t); acb_div(y[2], t, m3, prec);
  acb_div(y[4], x[4], x[1], prec); acb_div(y[5], x[5], x[1], prec);
  acb_clear(t);
}
static void chart_to_std_acb_c71(acb_t x[6], const acb_t y[6], const acb_t m2, const acb_t m3, slong prec) {
  acb_t t; acb_init(t);
  for (int k = 0; k < 6; k++) acb_set(x[k], y[k]);
  acb_mul(t, m3, y[2], prec); acb_add_si(t, t, 1, prec); acb_neg(t, t); acb_div(x[2], t, m2, prec);
  acb_mul(x[4], y[1], y[4], prec); acb_mul(x[5], y[1], y[5], prec);
  acb_clear(t);
}
