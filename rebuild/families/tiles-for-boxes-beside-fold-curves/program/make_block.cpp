// make_block.cpp TEXT.lean: how the tables were made: the rows 0x.. of one Lean text become a block; the block is read back and compared with the rows; prints its size, or writes it to a second argument
#include <cstdio>
#include <string>
#include "packed.h"
int main(int c, char** v) {
    if (c < 2) return 2; FILE* f = fopen(v[1], "rb"); if (!f) return 2; std::string t; char b[1 << 16]; size_t n; while ((n = fread(b, 1, sizeof b, f))) t.append(b, n); fclose(f); std::vector<Bytes> R; const auto x = [](char q) { return q >= '0' && q <= '9' ? q - '0' : q >= 'a' && q <= 'f' ? q - 'a' + 10 : -1; };
    for (size_t i = t.find("0x"); i != std::string::npos; i = t.find("0x", i)) { size_t j = i += 2; while (j < t.size() && x(t[j]) >= 0) j++; if (j - i < 1000) { i = j; continue; } Bytes r; for (size_t k = j; k > i; k -= k - i > 1 ? 2 : 1) r.push_back((uint8_t)(x(t[k - 1]) | (k - i > 1 ? x(t[k - 2]) << 4 : 0))); R.push_back(r); i = j; }
    const Bytes o = write_block(R, t.find(": tileOkK true ") != std::string::npos); printf("%zu rows, %zu bytes, %s\n", R.size(), o.size(), o[2] & 2 ? "kept as they are" : "read back the same"); if (c > 2) { f = fopen(v[2], "wb"); if (!f || fwrite(o.data(), 1, o.size(), f) != o.size() || fclose(f)) return 3; } return 0;
}
