// tables.h : the two kinds of tables and the texts that come out of them.  Fields stand between tabs.
//
// TUBES (P55N, P55L, P55E): a file is one line M and one line R for every tube,
//   M  module  head comment  further imports (comma)  form of the frame
//   R  number  comment (with a hole for the box)  form of the tube  program in a direction (or empty)
//      shifts of the packed numbers (or l: long form)
//      centre and half widths of the box (six whole numbers over 2^64)  start
//      factor of the radii (a = 9/8, b = 33/32, c = 2)
// KILL FILES (P55QT, P55QM, P55QC, P55QCM):
//   F  module  number of lines
//   then the lines of the Lean file with holes: @R and @I = the radii, a line  @T  number  start  factor  =
//   the definition of r<number>_T, the box in the comment as above.
// start: sixteen rough numbers (real and imaginary parts of the eight unknowns), or "=": the zero of the tube before.
#pragma once
#include "boxtext.h"
#include "kill.h"
#include <istream>
#include <memory>

inline vector<string> cut(const string& s, char c) {
  vector<string> v;
  size_t i = 0;
  for (;;) {
    size_t j = s.find(c, i);
    if (j == string::npos) {
      v.push_back(s.substr(i));
      return v;
    }
    v.push_back(s.substr(i, j - i));
    i = j + 1;
  }
}

inline I128 num(const string& s) {
  I128 v = 0;
  size_t i = s[0] == '-';
  for (; i < s.size(); i++) v = v * 10 + (s[i] - '0');
  return s[0] == '-' ? -v : v;
}

inline void three(const string& l, I128* o) {
  size_t i = l.find('[');
  int n = 0;
  string c;
  for (; i < l.size(); i++) {
    if (isdigit((unsigned char)l[i]) || l[i] == '-') c += l[i];
    else if (!c.empty()) {
      if (n < 3) o[n] = num(c);
      n++;
      c.clear();
    }
  }
  if (n != 3) FAIL("three numbers");
}

inline bool kindof(const string& com, string& kind, int& sg) {
  size_t i = com.find("kind "), j = com.find(", sign ");
  if (i == string::npos || j == string::npos || j < i) return false;
  kind = com.substr(i + 5, j - i - 5);
  sg = com[j + 7] == '-' ? -1 : 1;
  return true;
}

struct Shop {  // forms, directions, programs, one work place
  std::map<string, string> form;
  std::map<string, vector<long>> dir;
  std::map<string, Prog> prog;
  std::unique_ptr<Tube> W{new Tube};
  double before[16];
  bool has = false;
  std::ostream* digits = nullptr;  // when set: one line a tube, name, box and the digits of its centre polynomials

  void read_forms(const string& file) {
    std::ifstream f(file);
    if (!f) FAIL("no file " + file);
    string l, id, t;
    bool any = false;
    auto end = [&] {
      if (!id.empty()) form[id] = t;
    };
    while (getline(f, l)) {
      if (l.compare(0, 4, "=== ") == 0) {
        end();
        id = l.substr(4, l.find(' ', 4) - 4);
        t.clear();
        any = false;
      } else {
        if (any) t += "\n";
        t += l;
        any = true;
      }
    }
    end();
  }

  void read_dirs(const string& file) {
    std::ifstream f(file);
    if (!f) FAIL("no file " + file);
    string l;
    while (getline(f, l)) {
      auto v = cut(l, '\t');
      vector<long> d;
      for (auto& x : cut(v.at(1), ',')) d.push_back(atol(x.c_str()));
      dir[v[0]] = d;
    }
  }

  const Prog& program(const string& kind, int sg, const vector<long>& d) {
    string k = kind + std::to_string(sg);
    for (long q : d) k += "," + std::to_string(q);
    auto it = prog.find(k);
    if (it == prog.end()) it = prog.emplace(k, make_prog(kind, sg, d)).first;
    return it->second;
  }

  void start(const string& s, double* U) {
    if (s == "=") {
      if (!has) FAIL("no tube before");
      memcpy(U, before, sizeof before);
      return;
    }
    const char* p = s.c_str();
    for (int i = 0; i < 16; i++) {
      char* e;
      U[i] = strtod(p, &e);
      if (e == p) FAIL("sixteen start numbers");
      p = e;
    }
  }

  static void factor(char c, int& n, int& d) {
    if (c == 'a') {
      n = 9;
      d = 8;
    } else if (c == 'b') {
      n = 33;
      d = 32;
    } else if (c == 'c') {
      n = 2;
      d = 1;
    } else FAIL("factor");
  }

  void keep(const I128* x0) {
    for (int i = 0; i < 16; i++) before[i] = (double)x0[i] / 18446744073709551616.;
    has = true;
  }

  string tubes(const string& M, const vector<string>& L) {  // one line M, its lines R -> the text
    auto m = cut(M, '\t');
    vector<Row> R;
    vector<string> T;
    has = false;
    for (auto& x : L) {
      auto v = cut(x, '\t');
      if (v.size() != 9) FAIL("nine fields");
      Row w;
      w.k = atoi(v[1].c_str());
      w.dirref = v[4];
      w.sh = v[5] == "l" ? 'o' : v[5].find(',') != string::npos ? 's' : 'e';
      auto p = cut(v[6], ' ');
      if (p.size() != 6) FAIL("six numbers of the box");
      for (int q = 0; q < 3; q++) {
        w.pc[q] = num(p[q]);
        w.h[q] = num(p[3 + q]);
      }
      w.com = boxfill(v[2], w.pc, w.h);
      if (!kindof(w.com, w.kind, w.sg)) FAIL("comment");
      if (!w.dirref.empty()) {
        auto it = dir.find(w.dirref);
        if (it == dir.end()) FAIL("direction not known " + w.dirref);
        w.dir = it->second;
      }
      start(v[7], w.U);
      factor(v[8][0], w.num, w.den);
      I128 x0[16];
      Done d = make_tube(w, program(w.kind, w.sg, w.dir), *W, nullptr, x0);
      keep(x0);
      if (digits) {
        // 80 bits a field; the monomials x^a y^b z^c by degree, then by falling a, then by c
        static const Order6 O = [] {
          Order6 o;
          int n = 0;
          for (int g = 0; g <= 6; g++)
            for (int e = 0; e <= g; e++)
              for (int c = 0; c <= e; c++) o.ix[n++] = ixm[g - e][e - c][c];
          return o;
        }();
        string c;
        for (int j = 0; j < 8; j++)
          c += string(j ? ", (" : "(") + onenumber(W->X[j].r.c, 80, O) + ", " + onenumber(W->X[j].i.c, 80, O) + ")";
        *digits << 'r' << w.k << '\t' << d.val["pc"] << '\t' << d.val["h"] << '\t' << c << '\n';
      }
      T.push_back(tube_text(w, d, form.at(v[3])));
      R.push_back(w);
    }
    vector<string> ex;
    if (!m.at(3).empty()) ex = cut(m[3], ',');
    return file_text(m[1], m[2], ex, form.at(m.at(4)), R, T);
  }

  string kill(const vector<string>& L) {  // the lines with holes -> the text
    string o, kind;
    int sg = 0;
    I128 pc[3], h[3];
    size_t box = string::npos, pR = 0, pI = 0;
    bool hp = false, hh = false;
    has = false;
    for (auto& x : L) {
      if (!x.empty() && x[0] == '@') {
        auto v = cut(x, '\t');
        if (v.size() != 4 || v[0] != "@T" || !hp || !hh || !pR || pI < pR) FAIL("hole");
        const Prog& P = program(kind, sg, {});
        double U[16];
        start(v[2], U);
        I128 x0[16], y0[128];
        U128 r[16];
        int pr, wd, n, d;
        factor(v[3][0], n, d);
        if (!zero(P, pc, U, x0, y0, &pr)) FAIL("the zero is not found from the rough one");
        keep(x0);
        W->use(P);
        W->newton(pc, h, x0, y0);
        if (!radii(*W, n, d, r)) FAIL("no radii");
        string s = centre_list(*W, wd), q = "r" + v[1];
        auto u = [](U128 a) { return udec(a); };
        o.replace(pI, 2, list(r + 8, 8, u));
        o.replace(pR, 2, list(r, 8, u));
        if (box != string::npos) {
          size_t e = o.find('\n', box);
          o.replace(box, e - box, boxfill(o.substr(box, e - box), pc, h));
        }
        o += "noncomputable def " + q + "_T : RecD := ⟨" + q + "_pc, " + q + "_h, " + q + "_rR, " + q + "_rI, " +
             std::to_string(wd) + ", " + s + "⟩\n";
        pR = pI = 0;
        box = string::npos;
        hp = hh = false;
        continue;
      }
      if (x.compare(0, 4, "/-! ") == 0 && kindof(x, kind, sg))
        box = x.find("box @") == string::npos ? string::npos : o.size();
      if (x.find("_pc : List ℤ := [") != string::npos) {
        three(x, pc);
        hp = true;
      }
      if (x.find("_h : List ℤ := [") != string::npos) {
        three(x, h);
        hh = true;
      }
      if (x.size() > 2 && x[x.size() - 2] == '@') (x.back() == 'R' ? pR : pI) = o.size() + x.size() - 2;
      o += x;
      o += '\n';
    }
    return o;
  }

  // f(module, text) for every file of a table that want() asks for
  template <class A, class B>
  void all(std::istream& in, A want, B f) {
    string l, M;
    vector<string> L;
    auto done = [&] {
      if (!M.empty()) {
        string m = M.substr(2, M.find('\t', 2) - 2);
        f(m, tubes(M, L));
      }
      M.clear();
      L.clear();
    };
    while (getline(in, l)) {
      if (l[0] == 'M') {
        done();
        string m = l.substr(2, l.find('\t', 2) - 2);
        if (want(m)) M = l;
      } else if (l[0] == 'R') {
        if (!M.empty()) L.push_back(l);
      } else if (l[0] == 'F') {
        done();
        auto v = cut(l, '\t');
        long n = atol(v.at(2).c_str());
        bool w = want(v[1]);
        vector<string> K;
        for (long i = 0; i < n; i++) {
          if (!getline(in, l)) FAIL("the table ends too early");
          if (w) K.push_back(l);
        }
        if (w) f(v[1], kill(K));
      } else if (l[0] != '#') FAIL("line of the table: " + l.substr(0, 60));
    }
    done();
  }
};
