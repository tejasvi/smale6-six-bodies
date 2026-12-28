// content_sums.cpp - see content_sums.hpp and SPEC.md. No library but the C++ standard library.
#include "content_sums.hpp"

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstring>
#include <memory>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#if defined(__x86_64__)
#include <cpuid.h>
#include <immintrin.h>
#endif

namespace content_sums {

#ifndef CONTENT_SUMS_WORDS
#define CONTENT_SUMS_WORDS
#endif
const char* const words[] = {CONTENT_SUMS_WORDS nullptr};      // g++ -DCONTENT_SUMS_WORDS='"one", "two",' looks for them

namespace {

using Digest = std::array<uint8_t, 16>;
struct DigestHash {
    size_t operator()(const Digest& d) const { uint64_t x; std::memcpy(&x, d.data(), 8); return size_t(x); }
};

// ---------------------------------------------------------------- SHA-256
const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74,
    0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d,
    0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e,
    0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
const uint32_t H0[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};

inline uint32_t ror(uint32_t x, int k) { return (x >> k) | (x << (32 - k)); }

void blocksPlain(uint32_t h[8], const uint8_t* p, size_t n) {
    for (; n; n--, p += 64) {
        uint32_t w[64], v[8];
        for (int i = 0; i < 16; i++) w[i] = uint32_t(p[4 * i]) << 24 | uint32_t(p[4 * i + 1]) << 16 | uint32_t(p[4 * i + 2]) << 8 | p[4 * i + 3];
        for (int i = 16; i < 64; i++) {
            const uint32_t a = w[i - 15], b = w[i - 2];
            w[i] = w[i - 16] + (ror(a, 7) ^ ror(a, 18) ^ (a >> 3)) + w[i - 7] + (ror(b, 17) ^ ror(b, 19) ^ (b >> 10));
        }
        std::memcpy(v, h, 32);
        for (int i = 0; i < 64; i++) {
            const uint32_t t = v[7] + (ror(v[4], 6) ^ ror(v[4], 11) ^ ror(v[4], 25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + K[i] + w[i];
            const uint32_t m = (ror(v[0], 2) ^ ror(v[0], 13) ^ ror(v[0], 22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            v[7] = v[6]; v[6] = v[5]; v[5] = v[4]; v[4] = v[3] + t; v[3] = v[2]; v[2] = v[1]; v[1] = v[0]; v[0] = t + m;
        }
        for (int i = 0; i < 8; i++) h[i] += v[i];
    }
}

#if defined(__x86_64__)
__attribute__((target("sha,sse4.1,ssse3"), noinline)) void blocksFast(uint32_t h[8], const uint8_t* p, size_t n) {
#if defined(__AVX__)
    _mm256_zeroupper();      // on Intel processors the SHA instructions are some 25 times slower while the upper halves of the AVX registers are in use
#endif
    const __m128i order = _mm_set_epi64x(0x0c0d0e0f08090a0bLL, 0x0405060700010203LL);
    __m128i t = _mm_shuffle_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i*>(h)), 0xB1);
    __m128i b = _mm_shuffle_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i*>(h + 4)), 0x1B);
    __m128i a = _mm_alignr_epi8(t, b, 8);
    b = _mm_blend_epi16(b, t, 0xF0);
    for (; n; n--, p += 64) {
        const __m128i a0 = a, b0 = b;
        __m128i m[4];
        for (int i = 0; i < 4; i++) m[i] = _mm_shuffle_epi8(_mm_loadu_si128(reinterpret_cast<const __m128i*>(p + 16 * i)), order);
        for (int r = 0; r < 16; r++) {
            const __m128i k = _mm_add_epi32(m[r & 3], _mm_loadu_si128(reinterpret_cast<const __m128i*>(K + 4 * r)));
            b = _mm_sha256rnds2_epu32(b, a, k);
            a = _mm_sha256rnds2_epu32(a, b, _mm_shuffle_epi32(k, 0x0E));
            if (r < 12) {
                __m128i x = _mm_sha256msg1_epu32(m[r & 3], m[(r + 1) & 3]);
                x = _mm_add_epi32(x, _mm_alignr_epi8(m[(r + 3) & 3], m[(r + 2) & 3], 4));
                m[r & 3] = _mm_sha256msg2_epu32(x, m[(r + 3) & 3]);
            }
        }
        a = _mm_add_epi32(a, a0);
        b = _mm_add_epi32(b, b0);
    }
    t = _mm_shuffle_epi32(a, 0x1B);
    b = _mm_shuffle_epi32(b, 0xB1);
    _mm_storeu_si128(reinterpret_cast<__m128i*>(h), _mm_blend_epi16(t, b, 0xF0));
    _mm_storeu_si128(reinterpret_cast<__m128i*>(h + 4), _mm_alignr_epi8(b, t, 8));
}
bool hasSha() { unsigned a, b, c, d; return __get_cpuid_count(7, 0, &a, &b, &c, &d) && (b >> 29 & 1); }
const bool fast = hasSha();
inline void blocks(uint32_t h[8], const uint8_t* p, size_t n) { fast ? blocksFast(h, p, n) : blocksPlain(h, p, n); }
#else
inline void blocks(uint32_t h[8], const uint8_t* p, size_t n) { blocksPlain(h, p, n); }
#endif

// The message is put together in a buffer of its own; short messages take one block and no copy.
struct Message {
    alignas(16) uint8_t small[64];
    std::vector<uint8_t> large;
    size_t n = 0;
    void add(const void* p, size_t k) {
        if (large.empty() && n + k <= 55) { std::memcpy(small + n, p, k); n += k; return; }
        if (large.empty()) large.assign(small, small + n);
        const uint8_t* q = static_cast<const uint8_t*>(p);
        large.insert(large.end(), q, q + k);
        n += k;
    }
    void add(char c) { add(&c, 1); }
    void add(const char* s) { add(s, std::strlen(s)); }
    void add(const Digest& d) { add(d.data(), 16); }
    void add(const std::string& s) { add(s.data(), s.size()); }
    void full(uint8_t out[32]) {
        uint32_t h[8];
        std::memcpy(h, H0, 32);
        const uint64_t bits = uint64_t(n) * 8;
        if (large.empty()) {
            small[n] = 0x80;
            std::memset(small + n + 1, 0, 55 - n);
            for (int i = 0; i < 8; i++) small[63 - i] = uint8_t(bits >> (8 * i));
            blocks(h, small, 1);
        } else {
            large.push_back(0x80);
            while (large.size() % 64 != 56) large.push_back(0);
            for (int i = 7; i >= 0; i--) large.push_back(uint8_t(bits >> (8 * i)));
            blocks(h, large.data(), large.size() / 64);
        }
        for (int i = 0; i < 32; i++) out[i] = uint8_t(h[i / 4] >> (24 - 8 * (i % 4)));
        n = 0;
        large.clear();
    }
    Digest digest() {
        Digest r;
        if (large.empty()) {
            uint32_t h[8];
            std::memcpy(h, H0, 32);
            small[n] = 0x80;
            std::memset(small + n + 1, 0, 61 - n);
            small[62] = uint8_t(n >> 5);
            small[63] = uint8_t(n << 3);
            blocks(h, small, 1);
            for (int i = 0; i < 4; i++) { const uint32_t w = __builtin_bswap32(h[i]); std::memcpy(r.data() + 4 * i, &w, 4); }
            n = 0;
            return r;
        }
        uint8_t d[32];
        full(d);
        std::memcpy(r.data(), d, 16);
        return r;
    }
};

// ---------------------------------------------------------------- the file
struct Refused : std::runtime_error { using std::runtime_error::runtime_error; };

constexpr size_t HEAD = 96;      // "olean", version, .., load address at 80, root at 88

// all 16 digits of a word
inline void hexFull(uint64_t x, char* c) {
#if defined(__SSSE3__)
    const __m128i table = _mm_setr_epi8('0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'), low = _mm_set1_epi8(15);
    const __m128i w = _mm_cvtsi64_si128(static_cast<long long>(__builtin_bswap64(x)));
    const __m128i two = _mm_unpacklo_epi8(_mm_and_si128(_mm_srli_epi16(w, 4), low), _mm_and_si128(w, low));
    _mm_storeu_si128(reinterpret_cast<__m128i*>(c), _mm_shuffle_epi8(table, two));
#else
    for (int i = 15; i >= 0; i--, x >>= 4) c[i] = "0123456789abcdef"[x & 15];
#endif
}
// its digits without zeros in front (at least one)
inline void hexWord(uint64_t x, std::string& to) {
    char c[16];
    hexFull(x, c);
    int i = 0;
    while (i < 15 && c[i] == '0') i++;
    to.append(c + i, size_t(16 - i));
}

struct File {
    const uint8_t* b;
    size_t n;
    uint64_t base;
    uint64_t word(size_t at) const { uint64_t x; std::memcpy(&x, b + at, 8); return x; }
    static bool boxed(uint64_t v) { return v & 1; }
    // place of the object that a value points to; the whole object lies in the file
    size_t at(uint64_t v) const {
        if (boxed(v) || v < base + HEAD || v - base >= n || ((v - base) & 7)) throw Refused("a pointer leads out of the file");
        const size_t o = size_t(v - base);
        if (o + 8 > n || o + size(o) > n) throw Refused("an object goes over the end of the file");
        return o;
    }
    int tag(size_t o) const { return b[o + 7]; }
    int fields(size_t o) const { return b[o + 6]; }
    size_t size(size_t o) const {
        const int t = tag(o);
        if (t <= 244) { uint16_t s; std::memcpy(&s, b + o + 4, 2); if (s < 8u + 8u * fields(o)) throw Refused("a constructor object of a wrong size"); return s; }
        if (o + 32 > n) throw Refused("an object goes over the end of the file");
        switch (t) {
            case 246: { const uint64_t k = word(o + 8); if (k > n / 8) throw Refused("an array of a wrong size"); return 24 + 8 * k; }
            case 248: { const uint64_t k = word(o + 8); if (k > n) throw Refused("an array of a wrong size"); return 24 + k * b[o + 6]; }
            case 249: { const uint64_t k = word(o + 8); if (k > n || !k) throw Refused("a string of a wrong size"); return 32 + k; }
            case 250: { int32_t z; std::memcpy(&z, b + o + 12, 4); return 24 + 8 * size_t(z < 0 ? -int64_t(z) : z); }
            case 251: case 252: return 24;
            case 253: return 16;
        }
        throw Refused("an object of an unknown kind");
    }
    uint64_t field(size_t o, int i) const { if (tag(o) > 244 || i >= fields(o)) throw Refused("an object without the field that is read"); return word(o + 8 + 8 * i); }
    uint8_t byte(size_t o, size_t behind) const { const size_t p = o + 8 + 8 * fields(o) + behind; if (tag(o) > 244 || p >= o + size(o)) throw Refused("an object without the byte that is read"); return b[p]; }
    size_t length(size_t o) const { if (tag(o) != 246) throw Refused("no array"); return word(o + 8); }
    uint64_t element(size_t o, size_t i) const { return word(o + 24 + 8 * i); }
    const char* text(size_t o, size_t& k) const { if (tag(o) != 249) throw Refused("no string"); k = word(o + 8) - 1; return reinterpret_cast<const char*>(b + o + 32); }
    // a number in hexadecimal digits without zeros in front, "0" for zero, behind `to`
    void hexNat(uint64_t v, std::string& to) const {
        if (boxed(v)) { hexWord(v >> 1, to); return; }
        const size_t o = at(v);
        if (tag(o) != 250) throw Refused("no number");
        int32_t z;
        std::memcpy(&z, b + o + 12, 4);
        while (z > 0 && !word(o + 24 + 8 * size_t(z - 1))) z--;
        if (z <= 0) throw Refused("a negative or empty number");
        hexWord(word(o + 24 + 8 * size_t(z - 1)), to);
        const size_t n0 = to.size();
        to.resize(n0 + 16 * size_t(z - 1));
        char* c = &to[n0];
        for (int32_t i = z - 2; i >= 0; i--, c += 16) hexFull(word(o + 24 + 8 * size_t(i)), c);
    }
    std::string hexNat(uint64_t v) const { std::string r; hexNat(v, r); return r; }
};

// ---------------------------------------------------------------- names
struct Part { bool number; std::string text; };                 // one component of a name; a number as hexadecimal digits

bool digit(char c) { return c >= '0' && c <= '9'; }
bool begins(const std::string& s, const char* p) { return s.compare(0, std::strlen(p), p) == 0; }
bool numbered(const std::string& s, const char* p) { const size_t k = std::strlen(p); return begins(s, p) && s.size() > k && digit(s[k]); }
// is this component made and numbered by Lean?
bool helperPart(const std::string& s) {
    if (s.empty() || (s[0] != '_' && s[0] != 'm' && s[0] != 'e')) return false;
    for (const char* p : {"_proof_", "_simp_", "_aux_", "_abel_", "_nativeDecide_", "_eq_", "_lambda_"}) if (begins(s, p)) return true;
    return numbered(s, "match_") || numbered(s, "eq_");
}
// "_proof_3_1" -> "_proof"
std::string withoutNumbers(std::string s) {
    for (;;) {
        size_t k = s.size();
        while (k && digit(s[k - 1])) k--;
        if (k == s.size() || !k || s[k - 1] != '_') return s;
        s.resize(k - 1);
    }
}

constexpr uint32_t NONE = 0;

// Tables that a thread keeps from one file to the next; large ones are given back.
struct Room {
    std::vector<Digest> pool;
    std::vector<uint32_t> seen, seenS;
    std::vector<uint8_t> mark;
    template <class T> static void give(std::vector<T>& v) { if (v.capacity() * sizeof(T) > (size_t(256) << 20)) std::vector<T>().swap(v); else v.clear(); }
    void clear() { give(pool); give(seen); give(seenS); give(mark); }
};

// Constants that let a proof pass without the kernel's own work.
const char* const loopholes[][3] = {{"sorryAx", nullptr, nullptr}, {"Lean", "ofReduceBool", nullptr}, {"Lean", "ofReduceNat", nullptr}, {"Lean", "trustCompiler", nullptr}};

class Reader {
    const File& f;
    Message m;
    std::vector<Digest>& pool;                       // digests; number 0 = not known yet
    std::vector<uint32_t>&seen, &seenS;              // place / 8 -> number in pool: names, levels, expressions; seenS: expressions as statements see them
    std::vector<uint8_t>& mark;
    Digest loophole[4];
    bool used[4] = {false, false, false, false};
    std::unordered_map<uint32_t, Digest> ref, refS, bound;      // names of constants as expressions name them; names of bound variables
    std::unordered_map<Digest, size_t, DigestHash> local;       // full name -> constant of this file
    struct Const { size_t object, value; int kind; uint64_t name; bool open, helper; Digest body, bodyS; char state = 0, stateS = 0; };      // open: see SPEC.md; helper: an open one that Lean numbered
    std::unordered_map<Digest, Digest, DigestHash> groups;      // first type of a group -> digest of the group
    struct Group { std::unordered_map<uint32_t, uint32_t> seen; std::unordered_map<Digest, Digest, DigestHash> types; };      // expressions inside a group; its types and how they count
    std::vector<Const> consts;
    std::string digits;                              // room for the digits of one number
    void addNat(uint64_t v) { digits.clear(); f.hexNat(v, digits); m.add(digits); }
    bool path = false;
    std::set<std::string> inPrivate, inBound;        // module names

    // the components from `i` on up to the first number, written with points
    static std::string module(const std::vector<Part>& p, size_t i) {
        std::string s;
        if (i + 1 < p.size() && !p[i].number && p[i].text == "_internal") { if (!p[i + 1].number) return ""; i += 2; }
        for (; i < p.size() && !p[i].number; i++) s += (s.empty() ? "" : ".") + p[i].text;
        return i < p.size() ? s : "";
    }
    uint32_t put(const Digest& d) { pool.push_back(d); return uint32_t(pool.size() - 1); }

  public:
    Reader(const File& file, Room& room) : f(file), pool(room.pool), seen(room.seen), seenS(room.seenS), mark(room.mark) {
        pool.assign(1, Digest{});
        seen.assign(f.n / 8 + 1, NONE);
        for (int i = 0; i < 4; i++) { std::vector<Part> p; for (int j = 0; loopholes[i][j]; j++) p.push_back({false, loopholes[i][j]}); loophole[i] = nameOf(p); }
    }

    void look(const char* s, size_t k) { for (const char* const* w = words; *w && !path; w++) if (memmem(s, k, *w, std::strlen(*w))) path = true; }

    const Digest& name(uint64_t v) {
        static const Digest anonymous = [] { Message q; q.add("n"); return q.digest(); }();
        if (File::boxed(v)) return anonymous;
        const size_t o = f.at(v);
        if (seen[o >> 3]) return pool[seen[o >> 3]];
        const Digest p = name(f.field(o, 0));
        m.add("n"); m.add(p);
        if (f.tag(o) == 1) { size_t k; const char* s = f.text(f.at(f.field(o, 1)), k); m.add("s"); m.add(s, k); }
        else if (f.tag(o) == 2) { m.add("i"); addNat(f.field(o, 1)); }
        else throw Refused("no name");
        return pool[seen[o >> 3] = put(m.digest())];
    }
    std::vector<Part> parts(uint64_t v) {
        std::vector<Part> r;
        while (!File::boxed(v)) {
            const size_t o = f.at(v);
            if (f.tag(o) == 1) { size_t k; const char* s = f.text(f.at(f.field(o, 1)), k); r.push_back({false, std::string(s, k)}); }
            else if (f.tag(o) == 2) r.push_back({true, f.hexNat(f.field(o, 1))});
            else throw Refused("no name");
            v = f.field(o, 0);
        }
        std::reverse(r.begin(), r.end());
        return r;
    }
    Digest nameOf(const std::vector<Part>& p) {
        m.add("n");
        Digest d = m.digest();
        for (const Part& q : p) { m.add("n"); m.add(d); m.add(q.number ? "i" : "s"); m.add(q.text); d = m.digest(); }
        return d;
    }
    // _private.A.B.0.foo -> _private.foo : the module does not count
    static void dropModule(std::vector<Part>& p) {
        if (p.empty() || p[0].number || p[0].text != "_private") return;
        for (size_t i = 1; i < p.size(); i++) if (p[i].number) { p.erase(p.begin() + 1, p.begin() + long(i) + 1); return; }
    }
    static bool isHelper(const std::vector<Part>& p) { for (const Part& q : p) if (!q.number && helperPart(q.text)) return true; return false; }

    const Digest& level(uint64_t v) {
        static const Digest zero = [] { Message q; q.add("u0"); return q.digest(); }();
        if (File::boxed(v)) return zero;
        const size_t o = f.at(v);
        if (seen[o >> 3]) return pool[seen[o >> 3]];
        Digest a, b;
        switch (f.tag(o)) {
            case 0: return zero;
            case 1: a = level(f.field(o, 0)); m.add("u+"); m.add(a); break;
            case 2: case 3: a = level(f.field(o, 0)); b = level(f.field(o, 1)); m.add(f.tag(o) == 2 ? "um" : "ui"); m.add(a); m.add(b); break;
            case 4: a = boundName(f.field(o, 0)); m.add("up"); m.add(a); break;
            default: throw Refused("a level of an unknown kind");
        }
        return pool[seen[o >> 3] = put(m.digest())];
    }
    // the name of a bound variable or a universe parameter without what stands behind _@
    const Digest& boundName(uint64_t v) {
        if (File::boxed(v)) return name(v);
        const uint32_t o = uint32_t(f.at(v) >> 3);
        const auto w = bound.find(o);
        if (w != bound.end()) return w->second;
        std::vector<Part> p = parts(v);
        for (size_t i = 0; i < p.size(); i++) if (!p[i].number && p[i].text == "_@") { if (inBound.size() < 9) inBound.insert(module(p, i + 1)); p.resize(i); break; }
        return bound[o] = nameOf(p);
    }
    // a constant as an expression names it
    Digest constant(uint64_t v, bool statement) {
        auto& table = statement ? refS : ref;
        const uint32_t o = File::boxed(v) ? 0 : uint32_t(f.at(v) >> 3);
        const auto w = table.find(o);
        if (w != table.end()) return w->second;
        std::vector<Part> p = parts(v);
        const Digest full = name(v);
        for (int i = 0; i < 4; i++) used[i] |= full == loophole[i];
        const auto here = local.find(full);
        Digest d;
        if (here != local.end() && consts[here->second].helper) {
            const size_t i = here->second;
            if (statement && consts[i].kind == 2) { const Digest t = expression(f.field(f.at(f.field(consts[i].value, 0)), 2), true); m.add("T"); m.add(t); }
            else { const Digest t = body(i, statement); m.add("H"); m.add(t); }
            d = m.digest();
        } else {
            const bool helper = isHelper(p);
            const int kind = statement && here != local.end() ? consts[here->second].kind : -1;
            d = together(v);
            if (kind >= 5) { const Digest t = group(here->second); m.add("D"); m.add(d); m.add(t); d = m.digest(); }
            else if (helper) { m.add("r"); m.add(d); d = m.digest(); }
            else if ((kind == 1 || kind == 3) && consts[here->second].open) { const Digest t = body(here->second, true); m.add("D"); m.add(d); m.add(t); d = m.digest(); }
        }
        return table[o] = d;
    }

    size_t constantAt(uint64_t v) {
        const auto w = local.find(name(v));
        if (w == local.end()) throw Refused("a type or a constructor of a group is missing");
        return w->second;
    }
    // the inductive types that were declared together, with their constructors; i is one of the types, a constructor or a recursor
    Digest group(size_t i) {
        const auto all = [&](size_t j) { return f.field(consts[j].value, consts[j].kind == 5 ? 3 : 1); };
        if (consts[i].kind == 6) i = constantAt(f.field(consts[i].value, 1));
        if (consts[i].kind != 5 && consts[i].kind != 7) throw Refused("a constructor without its type");
        const uint64_t types = all(i);
        if (File::boxed(types)) throw Refused("a group without a type");
        const Digest first = name(f.field(f.at(types), 0));
        const auto w = groups.find(first);
        if (w != groups.end()) return w->second;
        Group g;
        for (uint64_t l = types; !File::boxed(l); l = f.field(f.at(l), 1)) { const uint64_t t = f.field(f.at(l), 0); const Digest d = together(t); g.types.emplace(name(t), d); }
        std::string text = "G";
        const auto put = [&](const Digest& d) { text.append(reinterpret_cast<const char*>(d.data()), 16); };
        const auto typeOf = [&](size_t j) { return f.field(f.at(f.field(consts[j].value, 0)), 2); };
        for (uint64_t l = types; !File::boxed(l); l = f.field(f.at(l), 1)) {
            const size_t j = constantAt(f.field(f.at(l), 0));
            if (consts[j].kind != 5) throw Refused("a group with a constant that is no type");
            put(together(consts[j].name));
            text += f.hexNat(f.field(consts[j].value, 1)) + "," + f.hexNat(f.field(consts[j].value, 2)) + ",";
            for (uint64_t u = f.field(f.at(f.field(consts[j].value, 0)), 1); !File::boxed(u); u = f.field(f.at(u), 1)) put(boundName(f.field(f.at(u), 0)));
            text += "|";
            put(expression(typeOf(j), true, &g));
            for (uint64_t c = f.field(consts[j].value, 4); !File::boxed(c); c = f.field(f.at(c), 1)) { const uint64_t n = f.field(f.at(c), 0); put(together(n)); put(expression(typeOf(constantAt(n)), true, &g)); }
        }
        m.add(text);
        return groups[first] = m.digest();
    }

    // expressions, children first, with a stack of our own; inside a group its types count by their names, so what is found there is kept apart
    struct Step { uint32_t place; bool ready; };
    struct Table {
        std::vector<uint32_t>* all;
        std::unordered_map<uint32_t, uint32_t>* few;
        uint32_t get(size_t i) const { if (all) return (*all)[i]; const auto w = few->find(uint32_t(i)); return w == few->end() ? NONE : w->second; }
        void set(size_t i, uint32_t v) { if (all) (*all)[i] = v; else (*few)[uint32_t(i)] = v; }
    };
    Digest named(uint64_t v, bool statement, Group* g) {
        if (g) { const auto w = g->types.find(name(v)); if (w != g->types.end()) return w->second; }
        return constant(v, statement);
    }
    Digest expression(uint64_t v, bool statement, Group* g = nullptr) {
        Table table{g ? nullptr : statement ? &seenS : &seen, g ? &g->seen : nullptr};
        if (table.all && table.all->empty()) table.all->assign(f.n / 8 + 1, NONE);
        const size_t root = f.at(v);
        std::vector<Step> stack{{uint32_t(root >> 3), false}};
        const auto done = [&](uint64_t w) { const size_t o = f.at(w); if (table.get(o >> 3)) return true; stack.push_back({uint32_t(o >> 3), false}); return false; };
        const auto get = [&](uint64_t w) -> const Digest& { return pool[table.get(f.at(w) >> 3)]; };
        size_t steps = 0;
        while (!stack.empty()) {
            const Step s = stack.back();
            const size_t o = size_t(s.place) << 3;
            if (table.get(s.place)) { stack.pop_back(); continue; }
            if (s.ready && ++steps > f.n) throw Refused("an expression that contains itself");
            const int t = f.tag(o);
            int from = 0, to = 0;                 // which fields are expressions
            switch (t) {
                case 0: case 3: case 4: case 9: break;
                case 5: from = 0; to = 2; break;
                case 6: case 7: from = 1; to = 3; break;
                case 8: from = 1; to = 4; break;
                case 10: from = 1; to = 2; break;
                case 11: from = 2; to = 3; break;
                default: throw Refused("an expression that is not finished, or of an unknown kind");
            }
            if (!s.ready) {
                stack.back().ready = true;
                bool all = true;
                for (int i = from; i < to; i++) all &= done(f.field(o, i));
                if (!all) continue;
            }
            Digest a;
            switch (t) {
                case 0: m.add("e#"); addNat(f.field(o, 0)); break;
                case 3: a = level(f.field(o, 0)); m.add("es"); m.add(a); break;
                case 4: {
                    a = named(f.field(o, 0), statement, g);
                    std::vector<Digest> us;
                    for (uint64_t l = f.field(o, 1); !File::boxed(l); l = f.field(f.at(l), 1)) us.push_back(level(f.field(f.at(l), 0)));
                    m.add("ec"); m.add(a);
                    for (const Digest& u : us) m.add(u);
                    break;
                }
                case 5: m.add("ea"); m.add(get(f.field(o, 0))); m.add(get(f.field(o, 1))); break;
                case 6: case 7:
                    a = boundName(f.field(o, 0));
                    m.add(t == 6 ? "el" : "ep"); m.add(char('0' + f.byte(o, 8))); m.add(a); m.add(get(f.field(o, 1))); m.add(get(f.field(o, 2)));
                    break;
                case 8:
                    a = boundName(f.field(o, 0));
                    m.add("et"); m.add(char('0' + f.byte(o, 8))); m.add(a); m.add(get(f.field(o, 1))); m.add(get(f.field(o, 2))); m.add(get(f.field(o, 3)));
                    break;
                case 9: {
                    const size_t l = f.at(f.field(o, 0));
                    if (f.tag(l) == 0) { m.add("en"); addNat(f.field(l, 0)); }
                    else { size_t k; const char* x = f.text(f.at(f.field(l, 0)), k); look(x, k); m.add("e\""); m.add(x, k); }
                    break;
                }
                case 10: m.add("em"); m.add(get(f.field(o, 1))); break;
                case 11: a = named(f.field(o, 0), statement, g); m.add("ej"); m.add(a); addNat(f.field(o, 1)); m.add("."); m.add(get(f.field(o, 2))); break;
            }
            const uint32_t q = put(m.digest());
            table.set(s.place, q);
            stack.pop_back();
        }
        return pool[table.get(root >> 3)];
    }

    // everything of a constant but its name
    Digest body(size_t i, bool statement) {
        Const& c = consts[i];
        char& state = statement ? c.stateS : c.state;
        if (state == 2) return statement ? c.bodyS : c.body;
        if (state == 1) throw Refused("a constant that contains itself");
        state = 1;
        const size_t v = c.value;
        const size_t cv = f.at(f.field(v, 0));       // name, universe parameters, statement
        std::vector<Digest> list;
        std::string head;
        const auto num = [&](int k) { return f.hexNat(f.field(v, k)); };
        const auto flag = [&](size_t k) { return std::string(1, char('0' + f.byte(v, k))); };
        const auto others = [&](uint64_t l) {        // the constants declared together with this one
            for (; !File::boxed(l); l = f.field(f.at(l), 1)) if (name(f.field(f.at(l), 0)) != name(c.name)) list.push_back(together(f.field(f.at(l), 0)));
        };
        uint64_t value = 0;
        switch (c.kind) {
            case 0: head = "ax" + flag(0); break;
            case 1: {
                const uint64_t h = f.field(v, 2);
                std::string hint;
                if (File::boxed(h)) hint = (h >> 1) == 0 ? "o" : (h >> 1) == 1 ? "a" : "?";
                else { const size_t o = f.at(h); uint32_t k; std::memcpy(&k, f.b + o + 8, 4); char s[16]; std::snprintf(s, sizeof s, "r%x", k); hint = s; }
                head = "de" + flag(0) + hint; value = f.field(v, 1); others(f.field(v, 3));
                break;
            }
            case 2: head = "th"; value = f.field(v, 1); others(f.field(v, 2)); break;
            case 3: head = "op" + flag(0); value = f.field(v, 1); others(f.field(v, 2)); break;
            case 4: head = "qu" + flag(0); break;
            case 5:
                head = "in" + num(1) + "," + num(2) + "," + num(5) + "," + flag(0) + flag(1) + flag(2);
                others(f.field(v, 3));
                for (uint64_t l = f.field(v, 4); !File::boxed(l); l = f.field(f.at(l), 1)) list.push_back(together(f.field(f.at(l), 0)));
                break;
            case 6: head = "ct" + num(2) + "," + num(3) + "," + num(4) + "," + flag(0); list.push_back(together(f.field(v, 1))); break;
            case 7:
                head = "re" + num(2) + "," + num(3) + "," + num(4) + "," + num(5) + "," + flag(0) + flag(1);
                others(f.field(v, 1));
                for (uint64_t l = f.field(v, 6); !File::boxed(l); l = f.field(f.at(l), 1)) {
                    const size_t r = f.at(f.field(f.at(l), 0));
                    const Digest a = together(f.field(r, 0)), e = expression(f.field(r, 2), statement);
                    m.add("R"); m.add(a); m.add(f.hexNat(f.field(r, 1))); m.add("."); m.add(e);
                    list.push_back(m.digest());
                }
                break;
            default: throw Refused("a constant of an unknown kind");
        }
        std::vector<Digest> us;
        for (uint64_t l = f.field(cv, 1); !File::boxed(l); l = f.field(f.at(l), 1)) us.push_back(boundName(f.field(f.at(l), 0)));
        const Digest type = expression(f.field(cv, 2), statement);
        Digest val{};
        if (value) val = expression(value, statement);
        m.add("B"); m.add(head); m.add("|");
        for (const Digest& d : list) m.add(d);
        m.add("|");
        for (const Digest& d : us) m.add(d);
        m.add("|"); m.add(type);
        if (value) m.add(val);
        const Digest r = m.digest();
        Const& c2 = consts[i];
        (statement ? c2.bodyS : c2.body) = r;
        (statement ? c2.stateS : c2.state) = 2;
        return r;
    }
    // N(Bare(n)): the name alone, never the content
    Digest together(uint64_t v) {
        std::vector<Part> p = parts(v);
        const bool helper = isHelper(p);
        dropModule(p);
        if (helper) for (Part& q : p) if (!q.number && helperPart(q.text)) q.text = withoutNumbers(q.text);
        return nameOf(p);
    }

    // strings in the stored tables
    void strings(uint64_t v) {
        std::vector<uint64_t> stack{v};
        while (!stack.empty() && !path) {
            const uint64_t w = stack.back();
            stack.pop_back();
            if (!w || File::boxed(w)) continue;
            const size_t o = f.at(w);
            if (mark[o >> 3]) continue;
            mark[o >> 3] = 1;
            const int t = f.tag(o);
            if (t <= 244) for (int i = 0; i < f.fields(o); i++) stack.push_back(f.field(o, i));
            else if (t == 246) for (size_t i = 0; i < f.length(o); i++) stack.push_back(f.element(o, i));
            else if (t == 249) { size_t k; const char* s = f.text(o, k); look(s, k); }
            else if (t == 251 || t == 252 || t == 253) stack.push_back(f.word(o + 8));
        }
    }

    void run(Sums& out) {
        const size_t root = f.at(f.word(88));
        if (f.tag(root) != 0 || f.fields(root) != 5) throw Refused("the root is no module data");
        const size_t imports = f.at(f.field(root, 0)), list = f.at(f.field(root, 2)), entries = f.at(f.field(root, 4));
        const size_t k = f.length(list);
        consts.reserve(k);
        for (size_t i = 0; i < k; i++) {
            const size_t o = f.at(f.element(list, i)), v = f.at(f.field(o, 0));
            Const c;
            c.object = o; c.value = v; c.kind = f.tag(o); c.name = f.field(f.at(f.field(v, 0)), 0);
            c.open = c.kind == 0 || c.kind == 2 || c.kind == 3 || (c.kind == 1 && f.byte(v, 0) == 1);
            c.helper = c.open && isHelper(parts(c.name));
            { const std::vector<Part> p = parts(c.name); if (!p.empty() && !p[0].number && p[0].text == "_private" && inPrivate.size() < 9) inPrivate.insert(module(p, 1)); }
            local.emplace(name(c.name), consts.size());
            consts.push_back(c);
            out.theorems += c.kind == 2;
            out.definitions += c.kind == 1;
        }
        out.constants = k;
        std::vector<Digest> all, said;
        for (size_t i = 0; i < k; i++) {
            const Digest d = body(i, false);
            if (consts[i].helper) { m.add("H"); m.add(d); }
            else { const Digest n = together(consts[i].name); m.add("C"); m.add(n); m.add(d); }
            all.push_back(m.digest());
        }
        bool any = false;
        for (size_t i = 0; i < k; i++) if (consts[i].kind == 0 || (consts[i].kind == 2 && !consts[i].helper)) {
            any = true;
            const size_t cv = f.at(f.field(consts[i].value, 0));
            std::vector<Digest> us;
            for (uint64_t l = f.field(cv, 1); !File::boxed(l); l = f.field(f.at(l), 1)) us.push_back(boundName(f.field(f.at(l), 0)));
            const Digest n = together(consts[i].name), t = expression(f.field(cv, 2), true);
            m.add(consts[i].kind == 2 ? "S" : "A"); m.add(n);
            for (const Digest& d : us) m.add(d);
            m.add("|"); m.add(t);
            said.push_back(m.digest());
        }
        for (int i = 0; i < 4; i++) if (used[i]) { m.add("Z"); m.add(loophole[i]); said.push_back(m.digest()); }
        const auto sum = [&](const char* word, std::vector<Digest>& v, bool withImports) {
            std::sort(v.begin(), v.end());
            v.erase(std::unique(v.begin(), v.end()), v.end());
            std::vector<Digest> im;
            if (withImports) for (size_t i = 0; i < f.length(imports); i++) {
                const size_t o = f.at(f.element(imports, i));
                const Digest n = name(f.field(o, 0));
                m.add("I"); m.add(n); for (size_t j = 0; j < 3; j++) m.add(char('0' + f.byte(o, j)));
                im.push_back(m.digest());
            }
            m.add(word);
            for (const Digest& d : v) m.add(d);
            m.add("imports");
            for (const Digest& d : im) m.add(d);
            const Digest d = m.digest();
            char s[17];
            for (int i = 0; i < 8; i++) std::snprintf(s + 2 * i, 3, "%02x", d[size_t(i)]);
            return std::string(s, 16);
        };
        out.content = sum("content", all, true);
        out.statements = any ? sum("statements", said, false) : out.content;
        out.address = f.base;
        std::string flags;
        mark.assign(f.n / 8 + 1, 0);
        bool w = false, h = false, dc = false, code = false;
        for (size_t i = 0; i < f.length(entries); i++) {
            const size_t e = f.at(f.element(entries, i)), a = f.at(f.field(e, 1));
            if (!f.length(a)) continue;
            std::string nm;
            for (const Part& q : parts(f.field(e, 0))) nm += "." + q.text;
            const auto has = [&](const char* s) { return nm.find(s) != std::string::npos; };
            if (has("lintLogExt")) w = true;
            else if (has("moduleDocExt")) h = true;
            else if (has("docStringExt")) dc = true;
            else if (has(".IR.") || has(".LCNF.")) { code = true; continue; }
            else if (has("exportedAxiomsExt") || has("declRangeExt") || has("namespacesExt") || has("noncomputableExt") || has("extraModUses")) continue;
            strings(f.field(e, 1));
        }
        if (w) flags += 'W';
        if (h) flags += 'H';
        if (dc) flags += 'D';
        if (code) flags += 'C';
        if (path) flags += 'P';
        out.flags = flags.empty() ? "-" : flags;
        for (const std::string& s : inPrivate) if (!s.empty()) out.modules += (out.modules.empty() ? "private:" : ";private:") + s;
        for (const std::string& s : inBound) if (!s.empty()) out.modules += (out.modules.empty() ? "bound:" : ";bound:") + s;
        if (out.modules.empty()) out.modules = "-";
    }
};

}  // namespace

std::string sums(const uint8_t* file, size_t size, Sums& out) {
    out = Sums();
    if (size < HEAD + 56 || std::memcmp(file, "olean", 5) || file[5] != 2) return "no compiled Lean file of header version 2";
    File f{file, size, 0};
    f.base = f.word(80);
    static thread_local Room room;
    std::string why;
    try { Reader(f, room).run(out); }
    catch (const Refused& e) { why = e.what(); }
    catch (const std::bad_alloc&) { why = "not enough memory"; }
    room.clear();
    return why;
}

}  // namespace content_sums
