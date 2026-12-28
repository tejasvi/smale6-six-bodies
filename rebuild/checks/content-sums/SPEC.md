# How the two sums of a compiled Lean file are made

Both programs of this folder, one in C++ and one in Lean, follow this page.

`H(x)` is the first 16 bytes of the SHA-256 sum of the bytes `x`. Quoted words are ASCII; `a b` stands for one thing written directly behind the other. `hex(n)` is a natural
number in lower-case hexadecimal digits without zeros in front (`0` for zero). A yes or no is written `1` or `0`.

## Names

    N(anonymous) = H("n")        N(p.s) = H("n" N(p) "s" s)   for a string s, in UTF-8        N(p.i) = H("n" N(p) "i" hex(i))   for a number i

* Private names. `Norm(n)`: when the first component of `n` is the string `_private`, the components behind it are dropped up to the first number, that number too.
  `_private.A.B.0.foo` becomes `_private.foo`: the module that the name carries does not count.
* Helpers. Lean makes small lemmas and functions by itself and numbers them (`thm._proof_1`, `f.match_1`); the numbers depend on the options of the compile. A string is a
  *helper component* when it begins with `_proof_`, `_simp_`, `_aux_`, `_abel_`, `_nativeDecide_`, `_eq_` or `_lambda_`, or with `match_` or `eq_` and a digit. A name with such
  a component is a *helper*. `Bare(n)` is `Norm(n)`, and in every helper component the endings `_` digits are cut off, as long as there is one (`_proof_3_1` becomes `_proof`).
  For names that are no helpers `Bare(n) = Norm(n)`.
* Names of bound variables and of universe parameters. `B(n)` is `N` of the components before the first component `_@`: what Lean writes behind it are the name of the module and
  numbers.

## Levels

    L(0) = H("u0")    L(u+1) = H("u+" L(u))    L(max u v) = H("um" L(u) L(v))    L(imax u v) = H("ui" L(u) L(v))    L(parameter n) = H("up" B(n))

## Expressions

    bound variable i          H("e#" hex(i))
    Sort u                    H("es" L(u))
    constant n with levels    H("ec" C(n) L(u1) L(u2) ..)
    f a                       H("ea" E(f) E(a))
    fun (x : t) => b          H("el" k B(x) E(t) E(b))         k = 0 (x : t), 1 {x : t}, 2 {{x : t}}, 3 [x : t]
    (x : t) -> b              H("ep" k B(x) E(t) E(b))
    let x : t := v; b         H("et" k B(x) E(t) E(v) E(b))    k = 1 for a `have` that Lean marks as not dependent, else 0
    natural number            H("en" hex(n))
    string                    H("e" quote s)                   quote = the character "
    expression with a note    H("em" E(e))                     what the note says does not count
    field i of e : S          H("ej" C(S) hex(i) "." E(e))

A constant of the same file is *open* when it is a theorem, an axiom, an opaque constant or a safe definition (no `unsafe` and no `partial` one). `C(n)`, a constant as an
expression names it:

1. `n` is an open helper of the same file: `H("H" Body(n))`. It counts by what it says.
2. `n` is any other helper: `H("r" N(Bare(n)))`.
3. every other constant: `N(Norm(n))`.

## Constants

    Body(c) = H("B" head "|" list "|" B(u1) B(u2) .. "|" E(type) E(value))      u1, u2, .. the universe parameters; E(value) only where there is a value

| kind | head | list | value |
|---|---|---|---|
| axiom | `ax` unsafe | | |
| definition | `de` safety hint; safety = 0 unsafe, 1 safe, 2 partial; hint = `o` opaque, `a` abbreviation, `r` hex(height) | others | yes |
| theorem | `th` | others | the proof |
| opaque constant | `op` unsafe | others | yes |
| quotient | `qu` k; k = 0 `Quot`, 1 `Quot.mk`, 2 `Quot.lift`, 3 `Quot.ind` | | |
| inductive type | `in` hex(parameters) `,` hex(indices) `,` hex(nested) `,` recursive unsafe reflexive | others, then the constructors | |
| constructor | `ct` hex(number) `,` hex(parameters) `,` hex(fields) `,` unsafe | the type | |
| recursor | `re` hex(parameters) `,` hex(indices) `,` hex(motives) `,` hex(minors) `,` k unsafe | others, then for each rule `H("R" N(Bare(constructor)) hex(fields) "." E(right side))` | |

*others* are the constants declared together with this one (the list `all` without the constant itself). Constants of the list count as `N(Bare(n))`.

## The sum CONTENT

Every constant gives one entry: an open helper `H("H" Body(c))`, every other constant `H("C" N(Bare(name)) Body(c))`. Every import gives `H("I" N(module) importAll isExported isMeta)`.

    CONTENT = the first 8 bytes, as 16 hexadecimal digits, of SHA-256("content" entries "imports" imports)

The entries stand in rising order (as strings of bytes), each one once; the imports stand in the order of the file.

## The sum STATEMENTS

`Es`, `Cs`, `BodyS` are made like `E`, `C`, `Body`, but a constant of the same file counts by what it says:

* an open helper: `Cs(n) = H("T" Es(its statement))` for a theorem, `H("H" BodyS(n))` else;
* an inductive type, a constructor or a recursor, whatever its name: `Cs(n) = H("D" N(Bare(n)) Group(T))`, where `T` is its inductive type;
* a safe definition or an opaque constant with a name of its own: `Cs(n) = H("D" N(Norm(n)) BodyS(n))`;
* everything else as in `C(n)`: `H("r" N(Bare(n)))` for a helper, `N(Norm(n))` for a name of its own.

`Group(T) = H("G" types)` goes through all inductive types that were declared together with `T` (the list `all`, in its order). Each type `t` gives

    N(Bare(t)) hex(parameters) "," hex(indices) "," B(u1) B(u2) .. "|" Et(type of t)    and then for each constructor c    N(Bare(c)) Et(type of c)

and `Et` is `Es`, but the types of the group count by their names, `N(Bare(n))`.

The entries:

* every theorem with a name of its own: `H("S" N(Norm(name)) B(u1) B(u2) .. "|" Es(statement))`;
* every axiom, helpers too: `H("A" N(Bare(name)) B(u1) B(u2) .. "|" Es(statement))`;
* for each of the constants `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` that an expression of the file names: `H("Z" N(its name))`. With them a proof
  can pass that the kernel has not checked by itself, so a file that uses one of them never has the sum of a file that does not.

    STATEMENTS = the first 8 bytes, as 16 hexadecimal digits, of SHA-256("statements" entries "imports")

When the file has no theorem with a name of its own and no axiom, STATEMENTS is CONTENT.

## What does not count

Comments, the comments that Lean stores too; positions in the source text; warnings and the paths in them; compiled code; the entries that attributes and other extensions leave
in the file; the layout and the load address of the file; the module name inside a private name; the numbers of helpers; what stands behind `_@` in the names of bound variables and
universe parameters; notes
inside expressions.
