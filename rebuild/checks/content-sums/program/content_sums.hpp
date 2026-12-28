// content_sums.hpp - two short sums of the CONTENT of one compiled Lean file (.olean, header version 2, Lean 4.35.0).
//
//   content      every constant of the file: name, kind, universe parameters, statement, value or proof, hints, safety; and the list of imports
//   statements   every theorem (and axiom) of the file: name, universe parameters, statement; a definition of the same file that a statement names is written out.
//                For a file without theorems it is the first sum.
//
// Neither sum depends on comments, positions, warnings, paths, compiled code, the layout or the load address of the file, nor on the numbers that Lean gives to the small
// lemmas which it makes by itself (thm._proof_1, f.match_1, ..): such a lemma counts by what it says. How the sums are made, byte by byte, stands in SPEC.md.
#pragma once
#include <cstddef>
#include <cstdint>
#include <string>

namespace content_sums {

struct Sums {
    std::string content, statements;             // 16 hexadecimal digits each
    uint64_t address = 0;                        // the load address in the head of the file
    size_t constants = 0, theorems = 0, definitions = 0;
    std::string flags;                           // W a stored warning, H a stored comment /-! .. -/, D a comment /-- .. -/, C compiled code, P one of the words of `words` in a stored text; "-" = none
    std::string modules;                         // module names inside the private names of the file's own constants, and inside the marks _@ of bound variables, in the form
};                                               // private:A.B;bound:C.D ; "-" = none. They name the module under which the file was compiled, when that was another one than today

// Reads a whole file that lies in memory (8 bytes aligned). Returns an empty string, or the reason why it cannot be read; then `out` says nothing.
std::string sums(const uint8_t* file, size_t size, Sums& out);

// Words that are looked for in stored comments, warnings and string literals (flag P); none, unless the program was built with some.
extern const char* const words[];

}  // namespace content_sums
