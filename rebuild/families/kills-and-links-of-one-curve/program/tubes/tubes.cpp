// tubes FORMS DIRECTIONS MODULE OUT < table
//     writes the Lean text of MODULE to OUT/<its path>.lean      (MODULE = - : of all modules of the table)
// tubes FORMS DIRECTIONS check PART PARTS < table
//     writes nothing, prints module and SHA-256 of its text (every PARTS-th file, beginning with PART)
// tubes FORMS DIRECTIONS digits MODULE < table
//     writes nothing, prints for every tube of MODULE: name, centre and half widths of the box, and the eight centre
//     polynomials as the kill files write them (this mode was added for them)
#include "tables.h"
#include <filesystem>
#include <iostream>

int main(int n, char** a) {
  if (n < 5) {
    fprintf(stderr,
            "usage: tubes FORMS DIRECTIONS MODULE|- OUT < table;  tubes FORMS DIRECTIONS check PART PARTS < table\n");
    return 2;
  }
  std::ios::sync_with_stdio(false);
  try {
    Shop S;
    S.read_forms(a[1]);
    S.read_dirs(a[2]);
    string what = a[3];
    long k = 0, bad = 0;
    if (what == "digits") {
      string m0 = a[4];
      S.digits = &std::cout;
      S.all(std::cin, [&](const string& m) { return m == m0; }, [&](const string&, const string&) { k++; });
      std::cout.flush();
      if (k != 1) {
        fprintf(stderr, "%s stands %ld times in this table\n", a[4], k);
        return 1;
      }
      return 0;
    }
    if (what == "check") {
      int p = atoi(a[4]), q = atoi(a[5]);
      long id = 0;
      S.all(
          std::cin, [&](const string&) { return id++ % q == p; },
          [&](const string& m, const string& t) {
            printf("%s\t%s\n", m.c_str(), sha256(t).c_str());
            fflush(stdout);
            k++;
          });
    } else
      S.all(
          std::cin, [&](const string& m) { return what == "-" || m == what; },
          [&](const string& m, const string& t) {
            string f = m;
            for (char& c : f)
              if (c == '.') c = '/';
            std::filesystem::path q = string(a[4]) + "/" + f + ".lean";
            std::filesystem::create_directories(q.parent_path());
            std::ofstream o(q, std::ios::binary);
            o << t;
            o.close();
            if (!o) {
              fprintf(stderr, "not written: %s\n", q.c_str());
              bad++;
            }
            k++;
          });
    if (bad) return 1;
    if (what != "check" && what != "-" && k != 1) {
      fprintf(stderr, "%s stands %ld times in this table\n", a[3], k);
      return 1;
    }
  } catch (std::exception& e) {
    fprintf(stderr, "FAULT: %s\n", e.what());
    return 1;
  }
  return 0;
}
