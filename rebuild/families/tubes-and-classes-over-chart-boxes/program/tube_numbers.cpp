// tube_numbers.cpp: the numbers of the certified tubes of one chart box, computed again from the box and the root.
// Plain double operations in a fixed order and no library function, so that every machine gives the same bits.
// The systems are straight-line programs over the pins (3 box variables, 2 unknowns of the reduced root, 5 row and 5 column powers of two) and n unknowns.
// For a class: solve the system on the torus grid N x N x N of the box, take the Fourier coefficients up to total degree 6 (= centre polynomials),
// then the inverse of the Jacobian along the centre polynomials, again by its Fourier coefficients (degree 2 or 6).
// Only the differences to the numbers of the texts, in units of the last place, are stored (adaptive range coder); so every text comes out byte for byte.
//   tube_numbers SYSTEMS enc CLS NUM FROM TO OUT     texts FROM .. TO-1 of a class list -> one chunk (see "the chunk")
//   tube_numbers SYSTEMS dec CHUNK OFFSET LENGTH CLS WHICH OUT       numbers of one text of a chunk (WHICH = its number in the chunk, or "all")
// compile: c++ -O3 -std=c++17 -ffp-contract=off -o tube_numbers tube_numbers.cpp       (never with -ffast-math)
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
static const int L = 16;                      // points treated at once
enum { FV, PV, CST, ADD, SUB, MUL, SMUL, NEG };
struct Node { int op, a, b; double re, im; unsigned mask; int slot; };
struct Prog { std::string name; int nf = 0, slots = 0; std::vector<Node> n; std::vector<int> outs; };
static std::map<std::string, Prog> P;
static void die(const char* s) { fprintf(stderr, "tube_numbers: %s\n", s); exit(3); }

static void load(const char* fn) {
    FILE* f = fopen(fn, "r"); if (!f) die("no program file");
    char nm[64], op[16]; int nf, cnt, no;
    while (fscanf(f, " P %63s %d %d %d", nm, &nf, &cnt, &no) == 4) {
        std::vector<Node> a(cnt);
        for (int i = 0; i < cnt; i++) {
            Node& t = a[i]; t = Node{0, -1, -1, 0, 0, 0, -1};
            if (fscanf(f, " %15s", op) != 1) die("short program");
            std::string o = op; int r = 0;
            if (o == "fv") { t.op = FV; r = fscanf(f, "%d", &t.a) - 1; }
            else if (o == "pv") { t.op = PV; r = fscanf(f, "%d", &t.a) - 1; }
            else if (o == "cst") { t.op = CST; r = fscanf(f, "%la %la", &t.re, &t.im) - 2; }
            else if (o == "smul") { t.op = SMUL; r = fscanf(f, "%la %d", &t.re, &t.a) - 2; }
            else if (o == "neg") { t.op = NEG; r = fscanf(f, "%d", &t.a) - 1; }
            else { t.op = o == "add" ? ADD : o == "sub" ? SUB : o == "mul" ? MUL : -1; if (t.op < 0) die("bad op"); r = fscanf(f, "%d %d", &t.a, &t.b) - 2; }
            if (r) die("bad node");
        }
        std::vector<int> outs(no); for (int& o : outs) if (fscanf(f, "%d", &o) != 1) die("bad outs");
        // keep what is needed, renumber, masks, slots
        std::vector<char> need(cnt, 0); for (int o : outs) need[o] = 1;
        for (int i = cnt - 1; i >= 0; i--) if (need[i] && a[i].op >= ADD) { need[a[i].a] = 1; if (a[i].b >= 0) need[a[i].b] = 1; }
        std::vector<int> nr(cnt, -1); Prog q; q.name = nm; q.nf = nf;
        for (int i = 0; i < cnt; i++) if (need[i]) {
            Node t = a[i];
            if (t.op >= ADD) { t.a = nr[t.a]; if (t.b >= 0) t.b = nr[t.b]; }
            t.mask = t.op == FV ? 1u << t.a : 0; if (t.op >= ADD) { t.mask = q.n[t.a].mask; if (t.b >= 0) t.mask |= q.n[t.b].mask; }
            nr[i] = (int)q.n.size(); q.n.push_back(t);
        }
        for (int o : outs) q.outs.push_back(nr[o]);
        int m = (int)q.n.size(); std::vector<int> last(m, -1); for (int i = 0; i < m; i++) if (q.n[i].op >= ADD) { last[q.n[i].a] = i; if (q.n[i].b >= 0) last[q.n[i].b] = i; }
        for (int o : q.outs) last[o] = m;
        std::vector<int> fre; std::vector<std::vector<int>> end(m + 1); for (int i = 0; i < m; i++) if (last[i] >= 0) end[last[i]].push_back(i);
        for (int i = 0; i < m; i++) { if (fre.empty()) fre.push_back(q.slots++); q.n[i].slot = fre.back(); fre.pop_back(); for (int j : end[i]) fre.push_back(q.n[j].slot); }
        P[nm] = q;
    }
    fclose(f);
}

struct V { double r[L], i[L]; };              // L complex numbers
struct Slot { V v, d[5]; };
static std::vector<Slot> W_;

static inline void vmul(V& o, const V& x, const V& y) { for (int k = 0; k < L; k++) { double a = x.r[k] * y.r[k], b = x.i[k] * y.i[k], c = x.r[k] * y.i[k], d = x.i[k] * y.r[k]; o.r[k] = a - b; o.i[k] = c + d; } }
static inline void vmul2(V& o, const V& dx, const V& y, const V& x, const V& dy) {
    for (int k = 0; k < L; k++) {
        double a = dx.r[k] * y.r[k] - dx.i[k] * y.i[k], b = dx.r[k] * y.i[k] + dx.i[k] * y.r[k];
        double c = x.r[k] * dy.r[k] - x.i[k] * dy.i[k], d = x.r[k] * dy.i[k] + x.i[k] * dy.r[k];
        o.r[k] = a + c; o.i[k] = b + d;
    }
}
// values (and derivatives by the unknowns) at L points
static void run(const Prog& p, const V* fv, const V* pv, V* F, V (*J)[5], bool der) {
    if ((int)W_.size() < p.slots + 1) W_.resize(p.slots + 1);
    static V zero; Slot tmp;
    for (const Node& t : p.n) {
        Slot& o = tmp;
        switch (t.op) {
            case FV: o.v = fv[t.a]; if (der) for (int k = 0; k < L; k++) o.d[t.a].r[k] = 1, o.d[t.a].i[k] = 0; break;
            case PV: o.v = pv[t.a]; break;
            case CST: for (int k = 0; k < L; k++) o.v.r[k] = t.re, o.v.i[k] = t.im; break;
            case NEG: { const Slot& x = W_[p.n[t.a].slot]; for (int k = 0; k < L; k++) o.v.r[k] = -x.v.r[k], o.v.i[k] = -x.v.i[k];
                if (der) for (int j = 0; j < 5; j++) if (t.mask >> j & 1) for (int k = 0; k < L; k++) o.d[j].r[k] = -x.d[j].r[k], o.d[j].i[k] = -x.d[j].i[k]; break; }
            case SMUL: { const Slot& x = W_[p.n[t.a].slot]; double c = t.re; for (int k = 0; k < L; k++) o.v.r[k] = c * x.v.r[k], o.v.i[k] = c * x.v.i[k];
                if (der) for (int j = 0; j < 5; j++) if (t.mask >> j & 1) for (int k = 0; k < L; k++) o.d[j].r[k] = c * x.d[j].r[k], o.d[j].i[k] = c * x.d[j].i[k]; break; }
            case ADD: case SUB: {
                const Slot &x = W_[p.n[t.a].slot], &y = W_[p.n[t.b].slot]; double s = t.op == ADD ? 1 : -1; unsigned mx = p.n[t.a].mask, my = p.n[t.b].mask;
                for (int k = 0; k < L; k++) o.v.r[k] = x.v.r[k] + s * y.v.r[k], o.v.i[k] = x.v.i[k] + s * y.v.i[k];
                if (der) for (int j = 0; j < 5; j++) {
                    bool a = mx >> j & 1, b = my >> j & 1;
                    if (a && b) for (int k = 0; k < L; k++) o.d[j].r[k] = x.d[j].r[k] + s * y.d[j].r[k], o.d[j].i[k] = x.d[j].i[k] + s * y.d[j].i[k];
                    else if (a) o.d[j] = x.d[j];
                    else if (b) for (int k = 0; k < L; k++) o.d[j].r[k] = s * y.d[j].r[k], o.d[j].i[k] = s * y.d[j].i[k];
                }
                break; }
            case MUL: {
                const Slot &x = W_[p.n[t.a].slot], &y = W_[p.n[t.b].slot]; unsigned mx = p.n[t.a].mask, my = p.n[t.b].mask;
                vmul(o.v, x.v, y.v);
                if (der) for (int j = 0; j < 5; j++) { bool a = mx >> j & 1, b = my >> j & 1; if (a && b) vmul2(o.d[j], x.d[j], y.v, x.v, y.d[j]); else if (a) vmul(o.d[j], x.d[j], y.v); else if (b) vmul(o.d[j], x.v, y.d[j]); }
                break; }
        }
        Slot& w = W_[t.slot]; w.v = o.v; if (der) for (int j = 0; j < 5; j++) if (t.mask >> j & 1) w.d[j] = o.d[j];
    }
    int n = p.nf;
    for (int i = 0; i < n; i++) { const Node& t = p.n[p.outs[i]]; const Slot& s = W_[t.slot]; F[i] = s.v; if (der) for (int j = 0; j < n; j++) J[i][j] = t.mask >> j & 1 ? s.d[j] : zero; }
}

struct C { double r, i; };
static inline C mul(C a, C b) { return C{a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C sub(C a, C b) { return C{a.r - b.r, a.i - b.i}; }
static inline C inv(C a) { double q = a.r * a.r + a.i * a.i; return C{a.r / q, -a.i / q}; }
static inline double mag(C a) { return std::fabs(a.r) + std::fabs(a.i); }
// inverse of A (partial pivoting); then steps with the value alone are products
static void inverse(int n, C A[5][5], C B[5][5]);
// solve A x = b for m right sides, partial pivoting; b is overwritten
static void solve(int n, C A[5][5], C (*b)[5], int m) {
    for (int c = 0; c < n; c++) {
        int p = c; for (int i = c + 1; i < n; i++) if (mag(A[i][c]) > mag(A[p][c])) p = i;
        if (p != c) { for (int j = c; j < n; j++) std::swap(A[p][j], A[c][j]); for (int j = 0; j < m; j++) std::swap(b[p][j], b[c][j]); }
        C q = inv(A[c][c]); for (int j = c + 1; j < n; j++) A[c][j] = mul(A[c][j], q); for (int j = 0; j < m; j++) b[c][j] = mul(b[c][j], q);
        for (int i = c + 1; i < n; i++) { C f = A[i][c]; for (int j = c + 1; j < n; j++) A[i][j] = sub(A[i][j], mul(f, A[c][j])); for (int j = 0; j < m; j++) b[i][j] = sub(b[i][j], mul(f, b[c][j])); }
    }
    for (int c = n - 1; c >= 0; c--) for (int i = 0; i < c; i++) { C f = A[i][c]; for (int j = 0; j < m; j++) b[i][j] = sub(b[i][j], mul(f, b[c][j])); }
}

static void inverse(int n, C A[5][5], C B[5][5]) { for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) B[i][j] = C{i == j ? 1.0 : 0.0, 0}; solve(n, A, B, n); }
// ---- the torus: w^k for 32 points
static double CR[32], CI[32];
static void roots() {
    const double c[9] = {1, 0.98078528040323044913, 0.92387953251128675613, 0.83146961230254523708, 0.70710678118654752440, 0.55557023301960222474, 0.38268343236508977173, 0.19509032201612826785, 0};
    for (int k = 0; k < 32; k++) { int q = k / 8, r = k % 8; double a = c[r], b = c[8 - r]; double x[4] = {a, -b, -a, b}, y[4] = {b, a, -b, -a}; CR[k] = x[q]; CI[k] = y[q]; }
}
typedef std::vector<C> G;                     // values on a grid M^3, index i0 M^2 + i1 M + i2
// coefficients 0 .. K-1 in every variable of the values on the grid M^3 (K <= M), result index a0 K^2 + a1 K + a2; the first value is taken out before and put back
static G coeffs(const G& x, int M, int K) {
    int st = 32 / M; C z = x[0]; G a(M * M * K), b(M * K * K), c(K * K * K);
    for (int i = 0; i < M * M; i++) for (int k = 0; k < K; k++) { C s{0, 0}; for (int j = 0; j < M; j++) { int e = (32 - st * j * k % 32) % 32; C t = mul(sub(x[i * M + j], z), C{CR[e], CI[e]}); s.r += t.r; s.i += t.i; } a[i * K + k] = s; }
    for (int i = 0; i < M; i++) for (int k = 0; k < K; k++) for (int l = 0; l < K; l++) { C s{0, 0}; for (int j = 0; j < M; j++) { int e = (32 - st * j * k % 32) % 32; C t = mul(a[(i * M + j) * K + l], C{CR[e], CI[e]}); s.r += t.r; s.i += t.i; } b[(i * K + k) * K + l] = s; }
    double f = 1.0 / (double)(M * M * M);
    for (int k = 0; k < K; k++) for (int l = 0; l < K * K; l++) { C s{0, 0}; for (int j = 0; j < M; j++) { int e = (32 - st * j * k % 32) % 32; C t = mul(b[j * K * K + l], C{CR[e], CI[e]}); s.r += t.r; s.i += t.i; } c[k * K * K + l] = C{s.r * f, s.i * f}; }
    c[0].r += z.r; c[0].i += z.i; return c;
}
// values on the grid M^3 of the polynomial with coefficients index a0 K^2 + a1 K + a2
static G values(const G& c, int K, int M) {
    int st = 32 / M; G a(K * K * M), b(K * M * M), x(M * M * M);
    for (int i = 0; i < K * K; i++) for (int j = 0; j < M; j++) { C s{0, 0}; for (int k = K - 1; k >= 0; k--) { int e = st * j * k % 32; C t = mul(c[i * K + k], C{CR[e], CI[e]}); s.r += t.r; s.i += t.i; } a[i * M + j] = s; }
    for (int i = 0; i < K; i++) for (int j = 0; j < M; j++) for (int l = 0; l < M; l++) { C s{0, 0}; for (int k = K - 1; k >= 0; k--) { int e = st * j * k % 32; C t = mul(a[(i * K + k) * M + l], C{CR[e], CI[e]}); s.r += t.r; s.i += t.i; } b[(i * M + j) * M + l] = s; }
    for (int j = 0; j < M; j++) for (int l = 0; l < M * M; l++) { C s{0, 0}; for (int k = K - 1; k >= 0; k--) { int e = st * j * k % 32; C t = mul(b[k * M * M + l], C{CR[e], CI[e]}); s.r += t.r; s.i += t.i; } x[j * M * M + l] = s; }
    return x;
}

static double box_[6];                        // centre and half width of s, sigma, gamma
static int STEPS = 8;
struct Red { std::vector<std::vector<G>> path; std::map<int, std::vector<G>> grid; std::vector<C> c; };   // the reduced root along the way, on the grids, at the centre
static Red RU[2]; static bool haveU[2];
static int NMAX;
static double last_step;

struct Pins { double e[10]; };                // the ten powers of two
// Newton for a list of points: par = the three box variables, red = the two reduced unknowns (or null)
static double newton(const Prog& p, int np, const G* par, const std::vector<G>* red, const Pins& q, std::vector<G>& z, int its, double tol, int more) {
    int n = p.nf; double worst = 0;
    for (int s = 0; s < np; s += L) {
        V pv[15], fv[5], F[5], J[5][5];
        for (int k = 0; k < L; k++) { int t = std::min(s + k, np - 1); for (int j = 0; j < 3; j++) pv[j].r[k] = par[j][t].r, pv[j].i[k] = par[j][t].i; for (int j = 0; j < 2; j++) { C u = red ? (*red)[j][t] : C{0, 0}; pv[3 + j].r[k] = u.r; pv[3 + j].i[k] = u.i; } for (int j = 0; j < 10; j++) pv[5 + j].r[k] = q.e[j], pv[5 + j].i[k] = 0; for (int j = 0; j < n; j++) fv[j].r[k] = z[j][t].r, fv[j].i[k] = z[j][t].i; }
        double w = 0; static C I[L][5][5]; int have = 0;
        for (int it = 0; it < its + more; it++) {
            bool full = !have || w > 1e-3 || it >= 4; run(p, fv, pv, F, J, full); w = 0;                // the matrix anew only while the steps are long
            for (int k = 0; k < L; k++) {
                C b[5]; for (int i = 0; i < n; i++) b[i] = C{F[i].r[k], F[i].i[k]};
                if (full) { C A[5][5]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = C{J[i][j].r[k], J[i][j].i[k]}; inverse(n, A, I[k]); }
                for (int i = 0; i < n; i++) { C d{0, 0}; for (int j = 0; j < n; j++) { C t = mul(I[k][i][j], b[j]); d.r += t.r; d.i += t.i; } fv[i].r[k] -= d.r; fv[i].i[k] -= d.i; double m = mag(d); if (!(m <= w)) w = m; }
            }
            have = 1; if (it + 1 >= its && w < tol) break;
        }
        if (!(w <= worst)) worst = w;
        for (int k = 0; k < L && s + k < np; k++) for (int j = 0; j < n; j++) z[j][s + k] = C{fv[j].r[k], fv[j].i[k]};
    }
    return worst;
}
static void params(int M, double sv, G* par) {
    int st = 32 / M; for (int j = 0; j < 3; j++) par[j].resize(M * M * M);
    for (int a = 0; a < M; a++) for (int b = 0; b < M; b++) for (int c = 0; c < M; c++) { int t = (a * M + b) * M + c, i[3] = {a * st, b * st, c * st}; for (int j = 0; j < 3; j++) { double r = box_[2 * j + 1] * sv; par[j][t] = C{box_[2 * j] + r * CR[i[j]], r * CI[i[j]]}; } }
}
// one system on the torus: from the centre outwards on 4^3 points, then 8^3, 16^3 (32^3) points, each grid from the polynomial of the one before
static void torus(const Prog& p, const Pins& q, std::vector<C> c, int N, const Red* red, Red& out) {
    int n = p.nf; std::vector<G> z(n); G par[3]; std::vector<G> r0;
    for (int j = 0; j < n; j++) z[j].assign(1, c[j]);
    for (int j = 0; j < 3; j++) par[j].assign(1, C{box_[2 * j], 0});
    if (red) { r0.resize(2); for (int j = 0; j < 2; j++) r0[j].assign(1, red->c[j]); }
    last_step = newton(p, 1, par, red ? &r0 : nullptr, q, z, 6, 1e-12, 6);
    out.c.resize(n); for (int j = 0; j < n; j++) out.c[j] = z[j][0];
    for (int j = 0; j < n; j++) z[j].assign(64, out.c[j]);
    out.path.assign(STEPS, {}); double w = 0;
    for (int s = 1; s <= STEPS; s++) { params(4, (double)s / STEPS, par); w = newton(p, 64, par, red ? &red->path[s - 1] : nullptr, q, z, 2, s < STEPS ? 1e-6 : 1e-10, 8); out.path[s - 1] = z; }
    out.grid.clear(); out.grid[4] = z;
    for (int M = 8; M <= N; M *= 2) {
        for (int j = 0; j < n; j++) z[j] = values(coeffs(z[j], M / 2, M / 2), M / 2, M);
        params(M, 1, par); w = newton(p, M * M * M, par, red ? &red->grid.at(M) : nullptr, q, z, 2, M < N ? 1e-10 : 1e-12, 8); out.grid[M] = z;
    }
    if (w > last_step) last_step = w;
}

// the 84 monomials in the order of the texts: by degree, then the exponent of the third, then of the second variable
static int MO[84][3];
static void monos() { int t = 0; for (int k = 0; k < 7; k++) for (int c = 0; c <= k; c++) for (int b = 0; b <= k - c; b++) { MO[t][0] = k - b - c; MO[t][1] = b; MO[t][2] = c; t++; } }

// ---------------------------------------------------------------- packed polynomials
typedef __int128 i128;
struct Poly { i128 v[84]; };
// a = e + 2^8 w + 2^16 m + 2^26 sum f_k 2^(w k), f_k = 2 |v_k| / 2^e + (v_k < 0)
static void unpack(const uint8_t* b, size_t n, Poly& p) {
    auto bits = [&](size_t at, int w) { unsigned __int128 r = 0; for (int k = 0; k < w; ) { size_t y = (at + k) >> 3; int o = (at + k) & 7, t = std::min(8 - o, w - k); unsigned x = y < n ? (b[y] >> o) & ((1u << t) - 1) : 0; r |= (unsigned __int128)x << k; k += t; } return r; };
    int e = (int)bits(0, 8), w = (int)bits(8, 8), m = (int)bits(16, 10); if (m > 84 || w > 120) die("packed number");
    for (int k = 0; k < 84; k++) { if (k >= m) { p.v[k] = 0; continue; } unsigned __int128 f = bits(26 + (size_t)w * k, w); i128 g = (i128)(f >> 1) << e; p.v[k] = f & 1 ? -g : g; }
}
static void pack(const Poly& p, std::vector<uint8_t>& out) {
    int m = 0, e = 0, w = 0; unsigned __int128 low = 0; for (int k = 0; k < 84; k++) if (p.v[k]) { m = k + 1; low |= (unsigned __int128)(p.v[k] < 0 ? -p.v[k] : p.v[k]); }
    if (low) while (!((low >> e) & 1)) e++;
    for (int k = 0; k < m; k++) { unsigned __int128 g = (unsigned __int128)(p.v[k] < 0 ? -p.v[k] : p.v[k]) >> e; int l = 0; while (g) { l++; g >>= 1; } w = std::max(w, l); } w++;
    std::vector<uint8_t> b((26 + (size_t)w * m + 7) / 8 + 1, 0); auto put = [&](size_t at, unsigned __int128 x, int n) { for (int k = 0; k < n; k++) if ((x >> k) & 1) b[(at + k) >> 3] |= 1 << ((at + k) & 7); };
    put(0, e, 8); put(8, w, 8); put(16, m, 10); for (int k = 0; k < m; k++) { unsigned __int128 g = (unsigned __int128)(p.v[k] < 0 ? -p.v[k] : p.v[k]) >> e; put(26 + (size_t)w * k, g << 1 | (p.v[k] < 0), w); }
    while (!b.empty() && !b.back()) b.pop_back();
    out.push_back(b.size() & 255); out.push_back(b.size() >> 8); out.insert(out.end(), b.begin(), b.end());
}
static double val(i128 v) { return (double)v * (1.0 / 1152921504606846976.0); }                        // unit 2^-60
static i128 whole(double x) { return (i128)std::nearbyint(x * 1152921504606846976.0); }
static i128 ulp(double x) { x = std::fabs(x) * 1152921504606846976.0; i128 u = 1; while (x >= 9007199254740992.0) { x *= .5; u *= 2; } return u; }   // last place of a double, at least 1

// ---------------------------------------------------------------- adaptive range coder, the same functions for writing and reading
// The function code follows Encoder::encode and Decoder::decode of libzpaq by Matt Mahoney, which is in the public domain
// (mattmahoney.net/zpaq); the step low += (low == 0) of libzpaq is left out.
struct Bit { uint16_t p = 32768; uint8_t n = 0; };      // chance of a 1 in units of 2^-16, and how often it was used (up to 40)
struct RC {
    bool rd; std::vector<uint8_t> o; const uint8_t *q = nullptr, *e = nullptr; uint32_t low = 0, high = 0xffffffffu, curr = 0;
    explicit RC(bool r) : rd(r) {}
    int get() { return q < e ? *q++ : 0; }
    void open(const uint8_t* b, size_t n) { q = b; e = b + n; for (int i = 0; i < 4; i++) curr = curr << 8 | get(); }
    int code(int y, uint32_t p) {
        uint32_t mid = low + (uint32_t)(((high - low) * (uint64_t)p) >> 16);        // split the range
        if (rd) y = curr <= mid;
        if (y) high = mid; else low = mid + 1;                                      // take one half
        while ((high ^ low) < 0x1000000) {                                          // equal leading bytes go out, or the next one comes in
            if (rd) curr = curr << 8 | get(); else o.push_back(high >> 24);
            high = high << 8 | 255; low = low << 8;
        }
        return y;
    }
    int bit(Bit& c, int y) {        // the chance moves towards the digit by 1 / (n + 1.5) of the distance and stays in 64 .. 65472
        y = code(y, c.p); int d = (y ? 65535 : 0) - c.p, v = c.p + d * 2 / (2 * c.n + 3);
        if (c.n < 40) c.n++;
        c.p = (uint16_t)std::min(65472, std::max(64, v)); return y;
    }
    unsigned raw(unsigned v, int n) { unsigned r = 0; for (int k = n - 1; k >= 0; k--) r = r << 1 | (unsigned)code(v >> k & 1, 32768); return r; }     // n digits, each with the chance 1/2
    void end() { if (!rd) for (int i = 0; i < 4; i++) { o.push_back(low >> 24); low <<= 8; } }
};
struct Num { Bit c[48][64], m1[64], m2[64][2]; };
// a whole number in the context k (expected size)
static i128 number(RC& r, Num& t, int k, i128 d) {
    unsigned __int128 a = d < 0 ? -(unsigned __int128)d : (unsigned __int128)d; int l = 0; if (!r.rd) { unsigned __int128 y = a; while (y) { l++; y >>= 1; } if (l > 62) l = 63; }
    int f = 1; for (int j = 5; j >= 0; j--) f = f << 1 | r.bit(t.c[k][f], l >> j & 1); l = f & 63;
    if (!l) return 0;
    if (l == 63) { unsigned __int128 y = a; unsigned w[4]; for (int j = 0; j < 4; j++) w[j] = r.raw((unsigned)(y >> 32 * j) , 32); y = 0; for (int j = 0; j < 4; j++) y |= (unsigned __int128)w[j] << 32 * j; a = y; }
    else if (l > 1) {
        unsigned __int128 y = 1; int b1 = r.bit(t.m1[l], (int)(a >> (l - 2) & 1)); y = y << 1 | b1; int left = l - 2;
        if (left) { int b2 = r.bit(t.m2[l][b1], (int)(a >> (left - 1) & 1)); y = y << 1 | b2; left--; }
        while (left) { int n = std::min(left, 16); unsigned g = r.raw((unsigned)(a >> (left - n) & ((1u << n) - 1)), n); y = y << n | g; left -= n; }
        a = y;
    } else a = 1;
    return r.raw(d < 0, 1) ? -(i128)a : (i128)a;
}
// differences of one kind: the expected size is (level of the last ones) x (pattern of the place), both learned on the way
struct Field {
    Num t; std::vector<double> h; double g = 4; explicit Field(int n) : h(n, 1.0) {}
    i128 code(RC& r, int place, double rate, i128 d) {
        double e = g * h[place] + .3; int k = 0; while (e >= 1.4142135623730951 && k < 47) { e *= .70710678118654757; k++; }
        d = number(r, t, k, d); double a = (double)(d < 0 ? -d : d); if (a > 1e7) a = 1e7; double q = a / h[place]; h[place] += (a / g - h[place]) * .01; if (h[place] < .01) h[place] = .01; g += (q - g) * rate; if (g < .05) g = .05; return d;
    }
};

// ---------------------------------------------------------------- the chunk
// For every text: number of blocks, then the blocks: 0 class (centre 5 x 2, inverse 25 x 2 polynomials), 1 reduced root with its inverse (2 x 2 and 4 x 2),
// 3 reduced root of a smaller box (its 2 x 2 polynomials come from the box above, so they lie a little farther from the computed ones), 4 the numbers as they are.
struct Block { std::string name, type, kind; int np = 0; double p[10]; int which = 0; };
struct Text { std::string mod, head, chart; double box[6]; std::vector<Block> b; };
static std::vector<std::string> cut(const std::string& s, char c) { std::vector<std::string> r; size_t a = 0; for (;;) { size_t b = s.find(c, a); r.push_back(s.substr(a, b == std::string::npos ? b : b - a)); if (b == std::string::npos) break; a = b + 1; } return r; }
static double two(int e) { double r = 1; for (; e > 0; e--) r *= 2; for (; e < 0; e++) r *= .5; return r; }
static std::vector<Text> read_cls(const char* fn, long from, long to) {
    FILE* f = fopen(fn, "r"); if (!f) die("no class list"); std::vector<Text> T; char* l = nullptr; size_t cap = 0; ssize_t n; long i = -1;
    while ((n = getline(&l, &cap, f)) > 0) {
        if (l[n - 1] == '\n') l[--n] = 0;
        if (l[0] == 'M') { if (++i >= to) break; if (i < from) continue; auto c = cut(l, '\t'); Text t; t.mod = c[1]; t.head = c[2]; size_t a = t.head.find("chart="); if (a != std::string::npos) t.chart = t.head.substr(a + 6, 2); auto b = cut(c[3], ','); if (b.size() != 6) die("box"); for (int k = 0; k < 6; k++) { i128 v = 0; const char* q = b[k].c_str(); while (*q == '(') q++; bool m = *q == '-'; if (m) q++; for (; *q >= '0' && *q <= '9'; q++) v = v * 10 + (*q - '0'); t.box[k] = val(m ? -v : v); } T.push_back(t); }
        else if (l[0] == 'B' && i >= from) {
            auto c = cut(l, '\t'); Block x; x.name = c[3]; x.type = c[4]; x.kind = c[5]; x.np = atoi(c[8].c_str()); for (int k = 0; k < 10; k++) x.p[k] = 1;
            if (x.type == "CRec") {
                x.which = x.kind.compare(0, 3, "v4c") == 0;
                for (int h = 0; h < 2; h++) { auto e = cut(c[11 + h], ','); if (e.size() != 5) die("exponents"); for (int k = 0; k < 5; k++) { if (e[k].empty() || e[k][0] == '=') die("not a power of two"); x.p[5 * h + k] = two(atoi(e[k].c_str())); } }
            } else x.which = x.name.back() == 'V';
            T.back().b.push_back(x);
        }
    }
    free(l); fclose(f); return T;
}
static std::vector<double> centre84(const G& z) { std::vector<double> o(168); G k = coeffs(z, NMAX, 7); for (int t = 0; t < 84; t++) { C v = k[(MO[t][0] * 7 + MO[t][1]) * 7 + MO[t][2]]; o[t] = v.r; o[84 + t] = v.i; } return o; }
static const Prog& prog(const std::string& s) { auto it = P.find(s); if (it == P.end()) die(s.c_str()); return it->second; }
// approximate inverse along the centre polynomials that hold
static std::vector<double> inverse_numbers(const Prog& p, const Pins& q, const Poly* cen, const Red* red, int N, int dy) {
    int n = p.nf, np = N * N * N, nc = dy == 2 ? 10 : 84, K = dy + 1; std::vector<G> cv(n), Y(n * n, G(np)); G par[3];
    for (int j = 0; j < n; j++) { G k(343, C{0, 0}); for (int t = 0; t < 84; t++) k[(MO[t][0] * 7 + MO[t][1]) * 7 + MO[t][2]] = C{val(cen[2 * j].v[t]), val(cen[2 * j + 1].v[t])}; cv[j] = values(k, 7, N); }
    params(N, 1, par);
    for (int s = 0; s < np; s += L) {
        V pv[15], fv[5], F[5], J[5][5];
        for (int k = 0; k < L; k++) { int t = s + k; for (int j = 0; j < 3; j++) pv[j].r[k] = par[j][t].r, pv[j].i[k] = par[j][t].i; for (int j = 0; j < 2; j++) { C u = red ? red->grid.at(N)[j][t] : C{0, 0}; pv[3 + j].r[k] = u.r; pv[3 + j].i[k] = u.i; } for (int j = 0; j < 10; j++) pv[5 + j].r[k] = q.e[j], pv[5 + j].i[k] = 0; for (int j = 0; j < n; j++) fv[j].r[k] = cv[j][t].r, fv[j].i[k] = cv[j][t].i; }
        run(p, fv, pv, F, J, true);
        for (int k = 0; k < L; k++) { C A[5][5], b[5][5]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = C{J[i][j].r[k], J[i][j].i[k]}; inverse(n, A, b); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Y[i * n + j][s + k] = b[i][j]; }
    }
    std::vector<double> o(2 * nc * n * n);
    for (int ij = 0; ij < n * n; ij++) { G k = coeffs(Y[ij], N, K); for (int t = 0; t < nc; t++) { C v = k[(MO[t][0] * K + MO[t][1]) * K + MO[t][2]]; o[2 * nc * ij + t] = v.r; o[2 * nc * ij + nc + t] = v.i; } }
    return o;
}
struct Models {
    Field cen{84}, cu{84}, y2{250}, y6{2100}, yu{40}, far{84}; Bit kind[4][8], deg, big[4], fine[4]; Num start, small, blocks;
};
static int tree(RC& r, Bit* b, int n, int v) { int f = 1; for (int j = n - 1; j >= 0; j--) f = f << 1 | r.bit(b[f], v >> j & 1); return f & ((1 << n) - 1); }
static const int FINE[4] = {20, 32, 44, 60};
// one text; the blocks hold its polynomials. Writing: all known. Reading: they are made; with make = false only the stream is read (to come to a later text of the chunk)
static double worst_c, worst_y;
static void text(RC& r, Models& M, Text* T, std::vector<std::vector<Poly>>& B, bool make) {
    int nb = (int)number(r, M.blocks, 0, (i128)B.size()); if (r.rd) B.assign(nb, {});
    if (make) { for (int k = 0; k < 6; k++) box_[k] = T->box[k]; NMAX = 16; haveU[0] = haveU[1] = false; if ((int)T->b.size() != nb) die("number of blocks"); }
    for (int i = 0; i < nb; i++) {
        Block* b = T ? &T->b[i] : nullptr; std::vector<Poly>& X = B[i]; int kd = 0; Pins q; const Prog* p = nullptr;
        if (!r.rd) kd = b->type == "CRec" ? 0 : X.size() == 12 ? 1 : X.size() == 4 ? 3 : 4;
        std::vector<double> c, y; double st[10]; int fi = 0, dy = 2; bool cls = false;
        auto run_system = [&](int n) {              // from the start (st) the numbers of the centre
            std::vector<C> s(n); for (int j = 0; j < n; j++) s[j] = C{st[2 * j], st[2 * j + 1]}; c.clear();
            if (cls) { static Red out; torus(*p, q, s, 16, &RU[b->which], out); for (int j = 0; j < 5; j++) { auto o = centre84(out.grid[16][j]); c.insert(c.end(), o.begin(), o.end()); } }
            else { torus(*p, q, s, 16, nullptr, RU[b->which]); haveU[b->which] = true; for (int j = 0; j < 2; j++) { auto o = centre84(RU[b->which].grid[16][j]); c.insert(c.end(), o.begin(), o.end()); } }
        };
        auto far = [&](int n) { double w = 0; for (int j = 0; j < n; j++) for (int t = 0; t < 84; t++) { double d = std::fabs(c[84 * j + t] - val(X[j].v[t])); if (!(d <= w)) w = d; } return w; };
        if (make) {
            cls = b->type == "CRec"; p = &prog(T->chart + (cls ? "." + b->kind : b->which ? ".UV" : ".U")); for (int k = 0; k < 10; k++) q.e[k] = b->p[k];
        }
        if (make && !r.rd && kd != 4) {             // writing: which start, which degree, which form
            int n = cls ? 5 : 2; if (cls && !haveU[b->which]) kd = 4;
            if (kd == 1) {                          // the row scales of the reduced root follow from the inverse
                for (int k = 0; k < 4; k++) st[k] = val(X[k].v[0]); run_system(2); auto y0 = inverse_numbers(*p, q, X.data(), nullptr, 16, 2);
                for (int j = 0; j < 2; j++) { double best = 0, ra = 1; for (int k = 0; k < 4; k++) { int at = 4 + 2 * ((k >> 1) * 2 + j) + (k & 1); double a = std::fabs(val(X[at].v[0])), z = std::fabs(y0[10 * (at - 4)]); if (z > best) { best = z; ra = a / z; } } int e = 0; while (ra < .70710678 && e < 60) { ra *= 2; e++; } while (ra > 1.4142136 && e > -60) { ra *= .5; e--; } q.e[j] = two(e); }
            }
            if (kd != 4) for (;; fi++) {
                double u = two(-FINE[fi]), w; for (int k = 0; k < 2 * n; k++) st[k] = std::nearbyint(val(X[k].v[0]) / u) * u;
                run_system(n); w = far(2 * n); if (w < 1e-9 || (kd == 3 && w < 1e-2) || fi == 3) { if (!(w < (kd == 3 ? 1e-2 : 1e-6))) kd = 4; break; }
            }
            if (cls) for (int k = 10; k < 60; k++) for (int t = 10; t < 84; t++) if (X[k].v[t]) dy = 6;
            if (kd == 1) for (int k = 4; k < 12; k++) for (int t = 10; t < 84; t++) if (X[k].v[t]) kd = 4;
        }
        kd = tree(r, M.kind[0], 3, kd);
        if (kd == 4) { int n = (int)number(r, M.small, 1, (i128)X.size()); X.resize(n); for (Poly& a : X) for (int t = 0; t < 84; t++) a.v[t] = number(r, M.far.t, 2, a.v[t]);
            if (make && !cls) { for (int k = 0; k < 4; k++) st[k] = val(X[k].v[0]); run_system(2); } continue; }
        if (kd == 1) for (int j = 0; j < 2; j++) { int e = 0; if (!r.rd) { double v = q.e[j]; while (v < 1) v *= 2, e--; while (v > 1) v *= .5, e++; } e = (int)number(r, M.small, 0, e); q.e[j] = two(e); }
        int n = kd == 0 ? 5 : 2; fi = tree(r, M.fine, 2, fi); double u = two(-FINE[fi]);
        for (int k = 0; k < 2 * n; k++) { i128 a = number(r, M.start, 3 + fi, make && !r.rd ? (i128)std::nearbyint(st[k] / u) : 0); st[k] = (double)a * u; }
        if (make && r.rd) run_system(n);
        if (r.rd) X.assign(kd == 0 ? 60 : kd == 1 ? 12 : 4, Poly{});
        Field& Fc = kd == 0 ? M.cen : kd == 1 ? M.cu : M.far; double w = 0;
        for (int j = 0; j < 2 * n; j++) for (int t = 0; t < 84; t++) {
            i128 d = 0, g = 0, un = 1; bool odd = false; if (make) { double x = c[84 * j + t]; g = whole(x); un = ulp(x); if (!r.rd) { d = X[j].v[t] - g; if (d % un) odd = true; else d /= un; } }
            if (r.bit(M.big[0], odd)) { d = number(r, M.small, 2, d); if (make) X[j].v[t] = g + d; } else { d = Fc.code(r, t, .1, d); if (make) X[j].v[t] = g + d * un; double a = (double)(d < 0 ? -d : d); if (a > w) w = a; }
        }
        if (kd == 0 && w > worst_c) worst_c = w;
        if (kd == 3) continue;
        if (kd == 0) dy = r.bit(M.deg, dy == 6) ? 6 : 2;
        int nc = dy == 2 ? 10 : 84; if (make) y = inverse_numbers(*p, q, X.data(), kd == 0 ? &RU[b->which] : nullptr, 16, dy);
        Field& Fy = kd == 1 ? M.yu : dy == 2 ? M.y2 : M.y6;
        for (int k = 0; k < 2 * n * n; k++) for (int t = 0; t < nc; t++) {
            Poly& a = X[2 * n + k]; i128 d = 0, g = 0, un = 1; bool odd = false; if (make) { double x = y[nc * k + t]; g = whole(x); un = ulp(x); if (!r.rd) { d = a.v[t] - g; if (d % un) odd = true; else d /= un; } }
            if (r.bit(M.big[1], odd)) { d = number(r, M.small, 3, d); if (make) a.v[t] = g + d; } else { d = Fy.code(r, (k >> 1) * nc + t, .1, d); if (make) a.v[t] = g + d * un; double z = (double)(d < 0 ? -d : d); if (z > worst_y) worst_y = z; }
        }
    }
}
static std::vector<uint8_t> bytes_of(const char* fn, long long off, long long len) { FILE* f = fopen(fn, "rb"); if (!f) die(fn); if (len < 0) { fseeko(f, 0, SEEK_END); len = ftello(f) - off; } fseeko(f, off, SEEK_SET); std::vector<uint8_t> b(len); if (len && fread(b.data(), 1, len, f) != (size_t)len) die("short file"); fclose(f); return b; }
static void split(const uint8_t* b, Text& t, std::vector<std::vector<Poly>>& B) { B.clear(); size_t at = 0; for (Block& x : t.b) { std::vector<Poly> v(x.np); for (Poly& p : v) { size_t n = b[at] | b[at + 1] << 8; unpack(b + at + 2, n, p); at += 2 + n; } B.push_back(v); } }

int main(int ac, char** av) {
    setvbuf(stdout, nullptr, _IOFBF, 1 << 16); if (ac < 7) die("usage: tube_numbers SYSTEMS enc CLS NUM FROM TO OUT | SYSTEMS dec CHUNK OFFSET LENGTH CLS WHICH OUT"); load(av[1]); roots(); monos(); std::string mode = av[2];
    if (mode == "enc") {
        long from = atol(av[5]), to = atol(av[6]); auto T = read_cls(av[3], from, to); long long off = -1, len = 0; std::vector<long long> at;
        { FILE* f = fopen(av[3], "r"); char* l = nullptr; size_t cap = 0; long i = -1; bool first = false; while (getline(&l, &cap, f) > 0) { if (l[0] == 'M') { if (++i >= to) break; first = true; if (i >= from) at.push_back(-1); } else if (i >= from) { auto c = cut(l, '\t'); long long o = atoll(c[9].c_str()), n = atoll(c[10].c_str()); if (first) { at.back() = o; first = false; if (off < 0) off = o; } len = o + n - off; } } free(l); fclose(f); }
        if (off < 0) off = 0; for (size_t i = at.size(); i-- > 0; ) if (at[i] < 0) at[i] = i + 1 < at.size() ? at[i + 1] : off + len;      // a text without packed numbers
        auto num = bytes_of(av[4], off, len); RC w(false); auto M = new Models; std::vector<std::vector<Poly>> B; size_t bad = 0, was = 0;
        for (size_t i = 0; i < T.size(); i++) { split(num.data() + (at[i] - off), T[i], B); worst_c = worst_y = 0; text(w, *M, &T[i], B, true); printf("T\t%s\t%zu\t%zu\t%.0f\t%.0f\n", T[i].mod.c_str(), i, w.o.size() - was, worst_c, worst_y); was = w.o.size(); }
        w.end(); FILE* f = fopen(av[7], "wb"); if (!f || fwrite(w.o.data(), 1, w.o.size(), f) != w.o.size() || fclose(f)) die("write");
        // read it back at once
        RC r(true); r.open(w.o.data(), w.o.size()); delete M; M = new Models; std::vector<uint8_t> all;
        for (size_t i = 0; i < T.size(); i++) { split(num.data() + (at[i] - off), T[i], B); text(r, *M, &T[i], B, true); for (size_t k = 0; k < B.size(); k++) for (Poly& p : B[k]) pack(p, all); if (all.size() < (size_t)((i + 1 < T.size() ? at[i + 1] : off + len) - off) || memcmp(all.data() + (at[i] - off), num.data() + (at[i] - off), all.size() - (at[i] - off))) { bad++; printf("DIFFERENT\t%s\n", T[i].mod.c_str()); all.assign(num.begin(), num.begin() + ((i + 1 < T.size() ? at[i + 1] : off + len) - off)); } }
        printf("CHUNK texts %zu numbers %lld bytes %zu different %zu\n", T.size(), len, w.o.size(), bad); return bad != 0;
    }
    if (mode == "dec") {                             // CHUNK OFFSET LENGTH CLS WHICH OUT; WHICH = number of the text in the chunk (CLS holds this text alone), or all (CLS holds all of them in order)
        if (ac < 9) die("dec CHUNK OFFSET LENGTH CLS WHICH OUT"); auto b = bytes_of(av[3], atoll(av[4]), atoll(av[5])); bool all = !strcmp(av[7], "all"); auto T = read_cls(av[6], 0, 1L << 40); if (T.empty()) die("empty class list");
        long which = all ? 0 : atol(av[7]); RC r(true); r.open(b.data(), b.size()); auto M = new Models; std::vector<std::vector<Poly>> B; std::vector<uint8_t> o;
        for (long i = 0; i < which; i++) { B.clear(); text(r, *M, nullptr, B, false); }
        for (size_t i = 0; i < (all ? T.size() : 1); i++) { B.clear(); text(r, *M, &T[i], B, true); for (auto& x : B) for (Poly& p : x) pack(p, o); }
        FILE* f = strcmp(av[8], "-") ? fopen(av[8], "wb") : stdout; if (!f || fwrite(o.data(), 1, o.size(), f) != o.size() || fclose(f)) die("write"); return 0;
    }
    die("mode");
}
