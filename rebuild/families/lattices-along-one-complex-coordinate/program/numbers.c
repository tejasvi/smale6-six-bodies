/* numbers.c: the floating-point part of the lattices, every operation in one fixed order, so that every processor gives the same digits.
   form 0 = the last digits of processors with AVX-512, form 1 = those of processors with AVX2 (the table names the form of each lattice).
   cc -O2 -ffp-contract=off -shared -fPIC -o numbers.so numbers.c -lm

   Linear systems and inverses: the order of the steps is that of numpy 2.5.3 and of OpenBLAS 0.3.34 (both BSD-3-Clause), found by comparing results number by
   number; no line of their code stands here.  The transform of 16 points takes the steps of pocketfft, the one inside numpy (Copyright (C) 2010-2022
   Max-Planck-Society, author Martin Reinecke, BSD-3-Clause); the code is our own. */
#include <math.h>
#include <stddef.h>
typedef struct { double r, i; } C;

static inline C num(double x) { return (C){x, 0}; }
static inline C add(C a, C b) { return (C){a.r + b.r, a.i + b.i}; }
static inline C sub(C a, C b) { return (C){a.r - b.r, a.i - b.i}; }
static inline C neg(C a) { return (C){-a.r, -a.i}; }
static inline C mul(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C square(C a) { return mul(a, a); }
static inline C cube(C a) { return mul(a, mul(a, a)); }

/* ------------------------------------------------------------------ the six equations and their derivatives by the six unknowns u[0] .. u[5]
   u[0] .. u[4]: the five coordinates of the chart that are not the parameter, u[5] = m3; e: the parameter.  The lines were printed by a computer algebra program;
   system.py has the equations in a readable form. */
static void equations2(const C *u, C m2, C e, C *f)
{
    f[0] = add(mul(mul(mul(neg(u[5]), square(u[0])), u[1]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(square(u[4]), add(mul(mul(neg(square(e)), u[5]), u[1]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1))))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    f[1] = add(neg(u[1]), mul(mul(square(u[2]), sub(num(1), u[1])), sub(mul(square(e), u[1]), num(1))));
    f[2] = add(mul(mul(neg(u[5]), square(u[0])), sub(mul(neg(m2), u[1]), num(1))), mul(mul(square(u[3]), add(neg(u[5]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1))))), add(add(mul(m2, u[1]), u[5]), num(1))));
    f[3] = add(add(mul(mul(cube(e), m2), u[1]), mul(cube(u[0]), sub(mul(neg(m2), u[1]), num(1)))), num(1));
    f[4] = add(sub(mul(mul(mul(cube(u[0]), cube(u[2])), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1))), mul(mul(u[1], cube(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(cube(u[4]), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    f[5] = sub(add(mul(mul(mul(mul(e, square(u[0])), cube(u[2])), add(mul(neg(square(e)), square(u[1])), num(1))), square(sub(mul(neg(m2), u[1]), num(1)))), mul(mul(e, cube(u[4])), sub(mul(mul(square(e), square(u[5])), square(u[1])), mul(square(u[0]), square(sub(mul(neg(m2), u[1]), num(1))))))), mul(mul(square(u[1]), cube(u[3])), sub(square(u[5]), mul(square(u[0]), square(sub(mul(neg(m2), u[1]), num(1)))))));
}
static void equations3(const C *u, C m2, C e, C *f)
{
    f[0] = add(mul(mul(neg(u[5]), u[1]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(square(u[4]), sub(sub(mul(neg(m2), u[1]), mul(mul(u[5], square(u[0])), u[1])), num(1))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    f[1] = add(neg(u[1]), mul(mul(square(u[2]), sub(num(1), u[1])), add(neg(square(e)), u[1])));
    f[2] = add(mul(neg(u[5]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(square(u[3]), add(add(mul(m2, u[1]), u[5]), num(1))), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1))));
    f[3] = sub(sub(add(mul(cube(e), cube(u[0])), mul(mul(m2, cube(u[0])), u[1])), mul(m2, u[1])), num(1));
    f[4] = add(add(mul(mul(mul(neg(cube(u[0])), u[1]), cube(u[3])), add(add(mul(m2, u[1]), u[5]), num(1))), mul(mul(cube(u[0]), cube(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)))), mul(mul(cube(u[2]), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1))));
    f[5] = add(add(mul(mul(mul(neg(e), square(u[1])), cube(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1))))), mul(mul(mul(e, cube(u[2])), sub(square(e), square(u[1]))), square(sub(mul(neg(m2), u[1]), num(1))))), mul(cube(u[4]), sub(mul(mul(square(u[5]), square(u[0])), square(u[1])), square(sub(mul(neg(m2), u[1]), num(1))))));
}
static void equations31(const C *u, C m2, C e, C *f)
{
    f[0] = add(mul(mul(neg(u[5]), u[1]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(square(u[4]), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))), sub(sub(mul(mul(neg(square(e)), u[5]), u[1]), mul(m2, u[1])), num(1))));
    f[1] = add(neg(u[1]), mul(mul(square(u[2]), sub(num(1), u[1])), add(neg(square(u[0])), u[1])));
    f[2] = add(mul(neg(u[5]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(square(u[3]), add(add(mul(m2, u[1]), u[5]), num(1))), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1))));
    f[3] = sub(sub(add(mul(mul(cube(e), m2), u[1]), mul(cube(e), cube(u[0]))), mul(m2, u[1])), num(1));
    f[4] = add(add(mul(mul(mul(neg(cube(e)), u[1]), cube(u[3])), add(add(mul(m2, u[1]), u[5]), num(1))), mul(mul(cube(e), cube(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)))), mul(mul(cube(u[2]), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1))));
    f[5] = add(add(mul(mul(mul(neg(u[0]), square(u[1])), cube(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1))))), mul(mul(mul(u[0], cube(u[2])), sub(square(u[0]), square(u[1]))), square(sub(mul(neg(m2), u[1]), num(1))))), mul(cube(u[4]), sub(mul(mul(square(e), square(u[5])), square(u[1])), square(sub(mul(neg(m2), u[1]), num(1))))));
}

static void derivatives2(const C *u, C m2, C e, C *a)
{
    for (int i = 0; i < 36; i++) a[i] = num(0);
    a[0] = add(mul(mul(mul(mul(neg(num(2)), u[5]), u[0]), u[1]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(mul(mul(num(2), u[0]), square(u[4])), sub(mul(neg(m2), u[1]), num(1))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    a[1] = add(add(sub(mul(mul(mul(m2, u[5]), square(u[0])), u[1]), mul(mul(u[5], square(u[0])), sub(mul(neg(m2), u[1]), num(1)))), mul(mul(square(u[4]), add(m2, u[5])), add(mul(mul(neg(square(e)), u[5]), u[1]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1)))))), mul(mul(square(u[4]), sub(mul(neg(square(e)), u[5]), mul(m2, square(u[0])))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    a[4] = mul(mul(mul(num(2), u[4]), add(mul(mul(neg(square(e)), u[5]), u[1]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1))))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)));
    a[5] = add(sub(mul(mul(mul(neg(square(e)), u[1]), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))), mul(mul(square(u[0]), u[1]), sub(mul(neg(m2), u[1]), num(1)))), mul(mul(u[1], square(u[4])), add(mul(mul(neg(square(e)), u[5]), u[1]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1))))));
    a[7] = sub(sub(mul(mul(square(e), square(u[2])), sub(num(1), u[1])), mul(square(u[2]), sub(mul(square(e), u[1]), num(1)))), num(1));
    a[8] = mul(mul(mul(num(2), u[2]), sub(num(1), u[1])), sub(mul(square(e), u[1]), num(1)));
    a[12] = add(mul(mul(mul(neg(num(2)), u[5]), u[0]), sub(mul(neg(m2), u[1]), num(1))), mul(mul(mul(mul(num(2), u[0]), square(u[3])), sub(mul(neg(m2), u[1]), num(1))), add(add(mul(m2, u[1]), u[5]), num(1))));
    a[13] = add(sub(mul(mul(m2, u[5]), square(u[0])), mul(mul(mul(m2, square(u[0])), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(mul(m2, square(u[3])), add(neg(u[5]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1))))));
    a[15] = mul(mul(mul(num(2), u[3]), add(neg(u[5]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1))))), add(add(mul(m2, u[1]), u[5]), num(1)));
    a[17] = sub(add(mul(neg(square(u[0])), sub(mul(neg(m2), u[1]), num(1))), mul(square(u[3]), add(neg(u[5]), mul(square(u[0]), sub(mul(neg(m2), u[1]), num(1)))))), mul(square(u[3]), add(add(mul(m2, u[1]), u[5]), num(1))));
    a[18] = mul(mul(num(3), square(u[0])), sub(mul(neg(m2), u[1]), num(1)));
    a[19] = sub(mul(cube(e), m2), mul(m2, cube(u[0])));
    a[24] = mul(mul(mul(mul(num(3), square(u[0])), cube(u[2])), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1)));
    a[25] = add(sub(sub(sub(mul(mul(mul(neg(m2), cube(u[0])), cube(u[2])), sub(num(1), u[1])), mul(mul(m2, u[1]), cube(u[3]))), mul(mul(cube(u[0]), cube(u[2])), sub(mul(neg(m2), u[1]), num(1)))), mul(cube(u[3]), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(cube(u[4]), add(m2, u[5])));
    a[26] = mul(mul(mul(mul(num(3), cube(u[0])), square(u[2])), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1)));
    a[27] = mul(mul(mul(neg(num(3)), u[1]), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)));
    a[28] = mul(mul(num(3), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)));
    a[29] = add(mul(neg(u[1]), cube(u[3])), mul(u[1], cube(u[4])));
    a[30] = add(sub(mul(mul(mul(mul(mul(num(2), e), u[0]), cube(u[2])), add(mul(neg(square(e)), square(u[1])), num(1))), square(sub(mul(neg(m2), u[1]), num(1)))), mul(mul(mul(mul(num(2), e), u[0]), cube(u[4])), square(sub(mul(neg(m2), u[1]), num(1))))), mul(mul(mul(mul(num(2), u[0]), square(u[1])), cube(u[3])), square(sub(mul(neg(m2), u[1]), num(1)))));
    a[31] = sub(sub(add(sub(mul(mul(mul(mul(mul(neg(num(2)), cube(e)), square(u[0])), u[1]), cube(u[2])), square(sub(mul(neg(m2), u[1]), num(1)))), mul(mul(mul(mul(mul(mul(num(2), e), m2), square(u[0])), cube(u[2])), add(mul(neg(square(e)), square(u[1])), num(1))), sub(mul(neg(m2), u[1]), num(1)))), mul(mul(e, cube(u[4])), add(mul(mul(mul(num(2), square(e)), square(u[5])), u[1]), mul(mul(mul(num(2), m2), square(u[0])), sub(mul(neg(m2), u[1]), num(1)))))), mul(mul(mul(mul(mul(num(2), m2), square(u[0])), square(u[1])), cube(u[3])), sub(mul(neg(m2), u[1]), num(1)))), mul(mul(mul(num(2), u[1]), cube(u[3])), sub(square(u[5]), mul(square(u[0]), square(sub(mul(neg(m2), u[1]), num(1)))))));
    a[32] = mul(mul(mul(mul(mul(num(3), e), square(u[0])), square(u[2])), add(mul(neg(square(e)), square(u[1])), num(1))), square(sub(mul(neg(m2), u[1]), num(1))));
    a[33] = mul(mul(mul(neg(num(3)), square(u[1])), square(u[3])), sub(square(u[5]), mul(square(u[0]), square(sub(mul(neg(m2), u[1]), num(1))))));
    a[34] = mul(mul(mul(num(3), e), square(u[4])), sub(mul(mul(square(e), square(u[5])), square(u[1])), mul(square(u[0]), square(sub(mul(neg(m2), u[1]), num(1))))));
    a[35] = sub(mul(mul(mul(mul(num(2), cube(e)), u[5]), square(u[1])), cube(u[4])), mul(mul(mul(num(2), u[5]), square(u[1])), cube(u[3])));
}
static void derivatives3(const C *u, C m2, C e, C *a)
{
    for (int i = 0; i < 36; i++) a[i] = num(0);
    a[0] = mul(mul(mul(mul(mul(neg(num(2)), u[5]), u[0]), u[1]), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)));
    a[1] = add(add(sub(mul(mul(m2, u[5]), u[1]), mul(u[5], sub(mul(neg(m2), u[1]), num(1)))), mul(mul(square(u[4]), sub(neg(m2), mul(u[5], square(u[0])))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)))), mul(mul(square(u[4]), add(m2, u[5])), sub(sub(mul(neg(m2), u[1]), mul(mul(u[5], square(u[0])), u[1])), num(1))));
    a[4] = mul(mul(mul(num(2), u[4]), sub(sub(mul(neg(m2), u[1]), mul(mul(u[5], square(u[0])), u[1])), num(1))), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)));
    a[5] = sub(add(mul(mul(mul(neg(square(u[0])), u[1]), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))), mul(mul(u[1], square(u[4])), sub(sub(mul(neg(m2), u[1]), mul(mul(u[5], square(u[0])), u[1])), num(1)))), mul(u[1], sub(mul(neg(m2), u[1]), num(1))));
    a[7] = sub(sub(mul(square(u[2]), sub(num(1), u[1])), mul(square(u[2]), add(neg(square(e)), u[1]))), num(1));
    a[8] = mul(mul(mul(num(2), u[2]), sub(num(1), u[1])), add(neg(square(e)), u[1]));
    a[12] = mul(mul(mul(mul(mul(neg(num(2)), square(e)), u[5]), u[0]), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)));
    a[13] = add(sub(mul(m2, u[5]), mul(mul(m2, square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(mul(m2, square(u[3])), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1))));
    a[15] = mul(mul(mul(num(2), u[3]), add(add(mul(m2, u[1]), u[5]), num(1))), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1)));
    a[17] = add(add(add(mul(mul(mul(neg(square(e)), square(u[0])), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1))), mul(m2, u[1])), mul(square(u[3]), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1)))), num(1));
    a[18] = add(mul(mul(num(3), cube(e)), square(u[0])), mul(mul(mul(num(3), m2), square(u[0])), u[1]));
    a[19] = sub(mul(m2, cube(u[0])), m2);
    a[24] = add(mul(mul(mul(mul(neg(num(3)), square(u[0])), u[1]), cube(u[3])), add(add(mul(m2, u[1]), u[5]), num(1))), mul(mul(mul(num(3), square(u[0])), cube(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    a[25] = sub(add(sub(sub(mul(mul(mul(neg(m2), cube(u[0])), u[1]), cube(u[3])), mul(mul(m2, cube(u[2])), sub(num(1), u[1]))), mul(mul(cube(u[0]), cube(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(mul(cube(u[0]), cube(u[4])), add(m2, u[5]))), mul(cube(u[2]), sub(mul(neg(m2), u[1]), num(1))));
    a[26] = mul(mul(mul(num(3), square(u[2])), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1)));
    a[27] = mul(mul(mul(mul(neg(num(3)), cube(u[0])), u[1]), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)));
    a[28] = mul(mul(mul(num(3), cube(u[0])), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)));
    a[29] = add(mul(mul(neg(cube(u[0])), u[1]), cube(u[3])), mul(mul(cube(u[0]), u[1]), cube(u[4])));
    a[30] = add(mul(mul(mul(mul(mul(neg(num(2)), cube(e)), square(u[5])), u[0]), square(u[1])), cube(u[3])), mul(mul(mul(mul(num(2), square(u[5])), u[0]), square(u[1])), cube(u[4])));
    a[31] = add(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), e), m2), square(u[1])), cube(u[3])), sub(mul(neg(m2), u[1]), num(1))), mul(mul(mul(mul(mul(num(2), e), m2), cube(u[2])), sub(square(e), square(u[1]))), sub(mul(neg(m2), u[1]), num(1)))), mul(mul(mul(mul(num(2), e), u[1]), cube(u[2])), square(sub(mul(neg(m2), u[1]), num(1))))), mul(mul(mul(mul(num(2), e), u[1]), cube(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1)))))), mul(cube(u[4]), add(mul(mul(num(2), m2), sub(mul(neg(m2), u[1]), num(1))), mul(mul(mul(num(2), square(u[5])), square(u[0])), u[1]))));
    a[32] = mul(mul(mul(mul(num(3), e), square(u[2])), sub(square(e), square(u[1]))), square(sub(mul(neg(m2), u[1]), num(1))));
    a[33] = mul(mul(mul(mul(neg(num(3)), e), square(u[1])), square(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1)))));
    a[34] = mul(mul(num(3), square(u[4])), sub(mul(mul(square(u[5]), square(u[0])), square(u[1])), square(sub(mul(neg(m2), u[1]), num(1)))));
    a[35] = add(mul(mul(mul(mul(mul(neg(num(2)), cube(e)), u[5]), square(u[0])), square(u[1])), cube(u[3])), mul(mul(mul(mul(num(2), u[5]), square(u[0])), square(u[1])), cube(u[4])));
}
static void derivatives31(const C *u, C m2, C e, C *a)
{
    for (int i = 0; i < 36; i++) a[i] = num(0);
    a[1] = add(add(sub(mul(mul(m2, u[5]), u[1]), mul(u[5], sub(mul(neg(m2), u[1]), num(1)))), mul(mul(square(u[4]), add(m2, u[5])), sub(sub(mul(mul(neg(square(e)), u[5]), u[1]), mul(m2, u[1])), num(1)))), mul(mul(square(u[4]), sub(mul(neg(square(e)), u[5]), m2)), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))));
    a[4] = mul(mul(mul(num(2), u[4]), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))), sub(sub(mul(mul(neg(square(e)), u[5]), u[1]), mul(m2, u[1])), num(1)));
    a[5] = sub(add(mul(mul(mul(neg(square(e)), u[1]), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1))), mul(mul(u[1], square(u[4])), sub(sub(mul(mul(neg(square(e)), u[5]), u[1]), mul(m2, u[1])), num(1)))), mul(u[1], sub(mul(neg(m2), u[1]), num(1))));
    a[6] = mul(mul(mul(neg(num(2)), u[0]), square(u[2])), sub(num(1), u[1]));
    a[7] = sub(sub(mul(square(u[2]), sub(num(1), u[1])), mul(square(u[2]), add(neg(square(u[0])), u[1]))), num(1));
    a[8] = mul(mul(mul(num(2), u[2]), sub(num(1), u[1])), add(neg(square(u[0])), u[1]));
    a[12] = mul(mul(mul(mul(mul(neg(num(2)), square(e)), u[5]), u[0]), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)));
    a[13] = add(sub(mul(m2, u[5]), mul(mul(m2, square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(mul(m2, square(u[3])), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1))));
    a[15] = mul(mul(mul(num(2), u[3]), add(add(mul(m2, u[1]), u[5]), num(1))), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1)));
    a[17] = add(add(add(mul(mul(mul(neg(square(e)), square(u[0])), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1))), mul(m2, u[1])), mul(square(u[3]), sub(sub(mul(mul(neg(square(e)), u[5]), square(u[0])), mul(m2, u[1])), num(1)))), num(1));
    a[18] = mul(mul(num(3), cube(e)), square(u[0]));
    a[19] = sub(mul(cube(e), m2), m2);
    a[25] = sub(sub(add(sub(mul(mul(mul(neg(cube(e)), m2), u[1]), cube(u[3])), mul(mul(cube(e), cube(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)))), mul(mul(cube(e), cube(u[4])), add(m2, u[5]))), mul(mul(m2, cube(u[2])), sub(num(1), u[1]))), mul(cube(u[2]), sub(mul(neg(m2), u[1]), num(1))));
    a[26] = mul(mul(mul(num(3), square(u[2])), sub(num(1), u[1])), sub(mul(neg(m2), u[1]), num(1)));
    a[27] = mul(mul(mul(mul(neg(num(3)), cube(e)), u[1]), square(u[3])), add(add(mul(m2, u[1]), u[5]), num(1)));
    a[28] = mul(mul(mul(num(3), cube(e)), square(u[4])), add(add(mul(m2, u[1]), mul(u[5], u[1])), num(1)));
    a[29] = add(mul(mul(neg(cube(e)), u[1]), cube(u[3])), mul(mul(cube(e), u[1]), cube(u[4])));
    a[30] = add(sub(add(mul(mul(mul(mul(mul(neg(num(2)), square(e)), square(u[5])), square(u[0])), square(u[1])), cube(u[3])), mul(mul(mul(num(2), square(u[0])), cube(u[2])), square(sub(mul(neg(m2), u[1]), num(1))))), mul(mul(square(u[1]), cube(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1)))))), mul(mul(cube(u[2]), sub(square(u[0]), square(u[1]))), square(sub(mul(neg(m2), u[1]), num(1)))));
    a[31] = add(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), m2), u[0]), square(u[1])), cube(u[3])), sub(mul(neg(m2), u[1]), num(1))), mul(mul(mul(mul(mul(num(2), m2), u[0]), cube(u[2])), sub(square(u[0]), square(u[1]))), sub(mul(neg(m2), u[1]), num(1)))), mul(mul(mul(mul(num(2), u[0]), u[1]), cube(u[2])), square(sub(mul(neg(m2), u[1]), num(1))))), mul(mul(mul(mul(num(2), u[0]), u[1]), cube(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1)))))), mul(cube(u[4]), add(mul(mul(mul(num(2), square(e)), square(u[5])), u[1]), mul(mul(num(2), m2), sub(mul(neg(m2), u[1]), num(1))))));
    a[32] = mul(mul(mul(mul(num(3), u[0]), square(u[2])), sub(square(u[0]), square(u[1]))), square(sub(mul(neg(m2), u[1]), num(1))));
    a[33] = mul(mul(mul(mul(neg(num(3)), u[0]), square(u[1])), square(u[3])), sub(mul(mul(square(e), square(u[5])), square(u[0])), square(sub(mul(neg(m2), u[1]), num(1)))));
    a[34] = mul(mul(num(3), square(u[4])), sub(mul(mul(square(e), square(u[5])), square(u[1])), square(sub(mul(neg(m2), u[1]), num(1)))));
    a[35] = add(mul(mul(mul(mul(mul(neg(num(2)), square(e)), u[5]), cube(u[0])), square(u[1])), cube(u[3])), mul(mul(mul(mul(num(2), square(e)), u[5]), square(u[1])), cube(u[4])));
}

/* ------------------------------------------------------------------ complex linear systems, at most 32 rows; matrices by columns with step ld
   f = 1: the products of a sum of two are fused (form 0), f = 0: every product is rounded */
static inline double pm(double a, double b, double c, double d, int f) { return f ? fma(a, b, -(c * d)) : a * b - c * d; }
static inline double pp(double a, double b, double c, double d, int f) { return f ? fma(a, b, c * d) : a * b + c * d; }
static void axpy(int n, C d, const C *x, C *y, int f)
{
    for (int i = 0; i < n; i++) { const double u = pm(d.r, x[i].r, d.i, x[i].i, f), v = pp(d.r, x[i].i, d.i, x[i].r, f); y[i].r += u; y[i].i += v; }
}
static C reciprocal(C z, int f)
{
    double q, d;
    if (fabs(z.r) >= fabs(z.i)) { q = z.i / z.r; d = 1. / (z.r * (f ? fma(q, q, 1.) : 1. + q * q)); return (C){d, -q * d}; }
    q = z.r / z.i; d = 1. / (z.i * (f ? fma(q, q, 1.) : 1. + q * q));
    return (C){q * d, -d};
}
static void swap(C *a, C *b) { const C t = *a; *a = *b; *b = t; }

/* y -= A x; rows in fours: the columns by 4, 2, 1 with four sums side by side */
static void minus_vector(int m, int n, const C *a, int ld, const C *x, C *y, int f)
{
    const int m1 = m - m % 4;
    if (n < 1) return;
    for (int i = 0; i < m; i++) {
        C s = {0, 0};
        if (i < m1)
            for (int j = 0; j < n;) {
                const int g = n - j >= 4 ? 4 : n - j >= 2 ? 2 : 1;
                const C z = a[i + j * ld];
                double rr = z.r * x[j].r, ir = z.i * x[j].r, ri = z.r * x[j].i, ii = z.i * x[j].i;
                for (int k = j + 1; k < j + g; k++) { const C w = a[i + k * ld]; rr = fma(w.r, x[k].r, rr); ir = fma(w.i, x[k].r, ir); ri = fma(w.r, x[k].i, ri); ii = fma(w.i, x[k].i, ii); }
                s.r += rr - ii; s.i += ir + ri; j += g;
            }
        else for (int j = 0; j < n; j++) { const C z = a[i + j * ld]; s.r += pm(z.r, x[j].r, z.i, x[j].i, f); s.i += pp(z.r, x[j].i, z.i, x[j].r, f); }
        y[i].r -= s.r; y[i].i -= s.i;
    }
}
/* c -= sum over k of a(., k) b(k) for a block of M = 4, 2 or 1 rows; wide: one of four and more columns done together */
static void minus_block(int M, int K, const C *a, int ld, const C *b, C *c, int form, int wide)
{
    for (int i = 0; i < M; i++) {
        double pr = 0, pi = 0;
        if (form && M == 4 && wide)
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; pr = fma(-z.i, b[k].i, fma(z.r, b[k].r, pr)); pi = fma(z.r, b[k].i, fma(z.i, b[k].r, pi)); }
        else if (form || M == 4) {
            double rr = 0, ri = 0, ir = 0, ii = 0;
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; rr = fma(z.r, b[k].r, rr); ri = fma(z.r, b[k].i, ri); ir = fma(z.i, b[k].r, ir); ii = fma(z.i, b[k].i, ii); }
            pr = rr - ii; pi = ri + ir;
        } else
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; const double t = fma(z.i, b[k].i, -pr), s = fma(z.r, b[k].i, pi); pr = fma(z.r, b[k].r, -t); pi = fma(z.i, b[k].r, s); }
        c[i].r -= pr; c[i].i -= pi;
    }
}
static void minus_scaled(const C u, const C z, C *c, int f) { const double p = pm(u.r, z.r, u.i, z.i, f), q = pp(u.r, z.i, u.i, z.r, f); c->r -= p; c->i -= q; }

/* elimination with row exchanges, column by column */
static void eliminate(int m, int n, C *a, int ld, int *piv, int form)
{
    for (int j = 0; j < n; j++) {
        C *b = a + j * ld;
        const int len = j < m ? j : m;
        for (int i = 0; i < len; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
        for (int i = 0; i < len - 1; i++) axpy(len - i - 1, (C){-b[i].r, -b[i].i}, a + i + 1 + i * ld, b + i + 1, !form);
        if (j >= m) continue;
        minus_vector(m - j, j, a + j, ld, b, b + j, !form);
        int p = j;
        double best = -1;
        for (int i = j; i < m; i++) { const double q = fabs(b[i].r) + fabs(b[i].i); if (q > best) { best = q; p = i; } }
        piv[j] = p;
        if (b[p].r == 0 && b[p].i == 0) continue;
        const C t = reciprocal(b[p], 0);
        if (p != j) for (int k = 0; k <= j; k++) swap(a + j + k * ld, a + p + k * ld);
        for (int i = j + 1; i < m; i++) { const double u = t.r * b[i].r - t.i * b[i].i, v = t.r * b[i].i + t.i * b[i].r; b[i].r = u; b[i].i = v; }
    }
}
/* one right side under the lower triangle with ones on the diagonal */
static void lower(int m, const C *a, int ld, C *c, int form)
{
    for (int r = 0; r < m;) {
        const int M = m - r >= 4 ? 4 : m - r >= 2 ? 2 : 1;
        if (r) minus_block(M, r, a + r, ld, c, c + r, form, 0);
        for (int i = r; i < r + M; i++) for (int k = i + 1; k < r + M; k++) minus_scaled(c[i], a[k + i * ld], c + k, !form);
        r += M;
    }
}
/* one right side under the upper triangle; d: reciprocals of the diagonal */
static void upper(int m, const C *a, int ld, const C *d, C *c, int form)
{
    int done = m;
    for (int s = 0; done > 0; s++) {
        if ((s == 0 && !(m & 1)) || (s == 1 && !(m & 2))) continue;
        const int M = s == 0 ? 1 : s == 1 ? 2 : 4, r = done - M;
        if (done < m) minus_block(M, m - done, a + r + done * ld, ld, c + done, c + r, form, 0);
        for (int i = done - 1; i >= r; i--) {
            c[i] = (C){pm(d[i].r, c[i].r, d[i].i, c[i].i, !form), pp(d[i].r, c[i].i, d[i].i, c[i].r, !form)};
            for (int k = r; k < i; k++) minus_scaled(c[i], a[k + i * ld], c + k, !form);
        }
        done = r;
    }
}
/* elimination in blocks of columns for ten and more rows */
static void factors(int m, int n, C *a, int ld, int *piv, int form)
{
    const int mn = m < n ? m : n, bl = (mn / 2 + 1) / 2 * 2;
    if (bl <= 4) { eliminate(m, n, a, ld, piv, form); return; }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl, q = n - j - jb, wide = q > 0 ? q / 6 * 6 + (q % 6 >= 4 ? 4 : 0) : 0;
        factors(m - j, jb, a + j + j * ld, ld, piv + j, form);
        for (int i = j; i < j + jb; i++) piv[i] += j;
        for (int k = j + jb; k < n; k++) {
            C *c = a + k * ld;
            for (int i = j; i < j + jb; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
            lower(jb, a + j + j * ld, ld, c + j, form);
            for (int r = j + jb; r < m;) { const int M = m - r >= 4 ? 4 : m - r >= 2 ? 2 : 1; minus_block(M, jb, a + r + j * ld, ld, c + j, c + r, form, k - j - jb < wide); r += M; }
        }
    }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl;
        for (int k = j; k < j + jb; k++) for (int i = j + jb; i < mn; i++) if (piv[i] != i) swap(a + k * ld + i, a + k * ld + piv[i]);
    }
}
/* inverses of cnt matrices of N rows, stored by rows */
int inverse(int cnt, int N, const double *A, double *out, int form)
{
    C a[1024], c[32], d[32];
    int piv[32];
    if (N > 32) return 1;
    for (int q = 0; q < cnt; q++) {
        const C *s = (const C *)A + (size_t)q * N * N;
        C *o = (C *)out + (size_t)q * N * N;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = s[i * N + j];
        factors(N, N, a, N, piv, form);
        for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
        for (int j = 0; j < N; j++) {
            for (int i = 0; i < N; i++) c[i] = (C){i == j, 0};
            for (int i = 0; i < N; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
            lower(N, a, N, c, form);
            upper(N, a, N, d, c, form);
            for (int i = 0; i < N; i++) o[i * N + j] = c[i];
        }
    }
    return 0;
}
/* A x = b with one right side: x in place of b */
void solve_one(int N, const C *A, C *b, int form)
{
    C a[1024], d[32];
    int piv[32];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    factors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
    for (int i = 0; i < N; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
    lower(N, a, N, b, form);
    upper(N, a, N, d, b, form);
}

/* ------------------------------------------------------------------ Newton's method and continuation */
static void equations(int chart, const C *u, C m2, C e, C *f) { if (chart == 2) equations2(u, m2, e, f); else if (chart == 3) equations3(u, m2, e, f); else equations31(u, m2, e, f); }
static void derivatives(int chart, const C *u, C m2, C e, C *a) { if (chart == 2) derivatives2(u, m2, e, a); else if (chart == 3) derivatives3(u, m2, e, a); else derivatives31(u, m2, e, a); }

/* the root of a^2 + b^2; where b is more than half of a: a^2 + b^2 = 2ab + (a - b)^2; only one of the two products is rounded.\n   C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019).  The C library's own function has another last digit in some versions */
static double length(C z)
{
    const double x = fabs(z.r), y = fabs(z.i), a = x > y ? x : y, b = x > y ? y : x;
    if (b <= a * 0x1p-54) return a + b;
    const double s = b + b, d = a - b;
    return s >= a ? sqrt(fma(s, a, d * d)) : sqrt(fma(a, a, b * b));
}
double length_of(C z) { return length(z); }
/* the solution near y at (m2, e); 1 = found */
int newton(int chart, int form, double tol, C *y, C m2, C e)
{
    for (int n = 0; n < 40; n++) {
        C a[36], f[6];
        double step = 0, size = 0;
        derivatives(chart, y, m2, e, a);
        equations(chart, y, m2, e, f);
        solve_one(6, a, f, form);
        for (int i = 0; i < 6; i++) {
            y[i] = sub(y[i], f[i]);
            if (!isfinite(y[i].r) || !isfinite(y[i].i)) return 0;
            const double p = length(f[i]), q = length(y[i]);
            if (p > step) step = p;
            if (q > size) size = q;
        }
        if (step < tol * (1 + size)) return 1;
    }
    return 0;
}
/* y followed from (s0, t0) to (s, t) in equal steps not longer than step.  times: a quotient by n is formed as a product with 1 / n */
int follow(int chart, int form, double tol, int times, C *y, const C *s0, const C *t0, const C *s, const C *t, double step)
{
    const C ds = sub(*s, *s0), dt = sub(*t, *t0);
    const double p = length(dt), q = length(ds);
    const int n = (int)((p > q ? p : q) / step) + 1;
    const double w = 1. / n;
    for (int k = 1; k <= n; k++) {
        C a = {ds.r * k, ds.i * k}, b = {dt.r * k, dt.i * k};
        if (times) { a.r *= w; a.i *= w; b.r *= w; b.i *= w; } else { a.r /= n; a.i /= n; b.r /= n; b.i /= n; }
        if (!newton(chart, form, tol, y, add(*s0, a), add(*t0, b))) return 0;
    }
    return 1;
}

/* ------------------------------------------------------------------ Fourier sums over 16 points, sum of x[j] exp(-2 pi i j k / 16) */
static const double H = 0x1.6a09e667f3bcdp-1;
static const C turn[8] = {{1, 0}, {0x1.d906bcf328d46p-1, 0x1.87de2a6aea963p-2}, {0x1.6a09e667f3bccp-1, 0x1.6a09e667f3bcdp-1}, {0x1.87de2a6aea963p-2, 0x1.d906bcf328d46p-1},
                          {0, 1}, {-0x1.87de2a6aea963p-2, 0x1.d906bcf328d46p-1}, {-0x1.6a09e667f3bcdp-1, 0x1.6a09e667f3bccp-1}, {-0x1.d906bcf328d46p-1, 0x1.87de2a6aea963p-2}};
static inline C quarter(C a) { return (C){a.i, -a.r}; }
static void fourier16(C *x, int step)
{
    C h[16], o[16];
    for (int i = 0; i < 8; i++) {
        const C a = x[i * step], b = x[(i + 8) * step], d = sub(a, b), w = turn[i];
        h[i] = add(a, b);
        h[i + 8] = i ? (C){d.r * w.r + d.i * w.i, d.i * w.r - d.r * w.i} : d;
    }
    for (int k = 0; k < 2; k++) {
        const C *q = h + 8 * k;
        C a1 = add(q[1], q[5]), a5 = sub(q[1], q[5]), a3 = add(q[3], q[7]), a7 = quarter(sub(q[3], q[7])), u;
        u = a1; a1 = add(u, a3); a3 = quarter(sub(u, a3));
        u = a5; a5 = add(u, a7); a7 = sub(u, a7);
        a5 = (C){H * (a5.r + a5.i), H * (a5.i - a5.r)};
        a7 = (C){H * (a7.i - a7.r), H * (-a7.r - a7.i)};
        const C a0 = add(q[0], q[4]), a4 = sub(q[0], q[4]), a2 = add(q[2], q[6]), a6 = quarter(sub(q[2], q[6]));
        u = add(a0, a2); o[k] = add(u, a1); o[k + 8] = sub(u, a1);
        u = sub(a0, a2); o[k + 4] = add(u, a3); o[k + 12] = sub(u, a3);
        u = add(a4, a6); o[k + 2] = add(u, a5); o[k + 10] = sub(u, a5);
        u = sub(a4, a6); o[k + 6] = add(u, a7); o[k + 14] = sub(u, a7);
    }
    for (int i = 0; i < 16; i++) x[i * step] = o[i];
}

/* ------------------------------------------------------------------ Taylor coefficients of a solution over m2 = s0 + a, e = t0 + b with |a| = rs, |b| = rt
   y: the solution at (s0, t0); cy[p][q][i], cj[p][q][i][j]: coefficients of (a / rs)^p (b / rt)^q of the unknowns and of the inverse of the matrix of derivatives;
   cap: longest step of the continuation, 0 = none.  1 = found */
static const C circle[16] = {{0x1.0000000000000p+0, 0x0.0p+0}, {0x1.d906bcf328d46p-1, 0x1.87de2a6aea963p-2}, {0x1.6a09e667f3bcdp-1, 0x1.6a09e667f3bccp-1}, {0x1.87de2a6aea964p-2, 0x1.d906bcf328d46p-1},
    {0x1.1a62633145c07p-54, 0x1.0000000000000p+0}, {-0x1.87de2a6aea962p-2, 0x1.d906bcf328d46p-1}, {-0x1.6a09e667f3bccp-1, 0x1.6a09e667f3bcdp-1}, {-0x1.d906bcf328d46p-1, 0x1.87de2a6aea965p-2},
    {-0x1.0000000000000p+0, 0x1.1a62633145c07p-53}, {-0x1.d906bcf328d47p-1, -0x1.87de2a6aea961p-2}, {-0x1.6a09e667f3bcep-1, -0x1.6a09e667f3bccp-1}, {-0x1.87de2a6aea96dp-2, -0x1.d906bcf328d44p-1},
    {-0x1.a79394c9e8a0ap-53, -0x1.0000000000000p+0}, {0x1.87de2a6aea967p-2, -0x1.d906bcf328d45p-1}, {0x1.6a09e667f3bcbp-1, -0x1.6a09e667f3bcep-1}, {0x1.d906bcf328d44p-1, -0x1.87de2a6aea96ep-2}};
int taylor(int chart, int form, double tol, double cap, const C *y, double s0, const C *t0, double rs, double rt, C *cy, C *cj)
{
    const double ps = cap > 0 && cap < rs / 4 ? cap : rs / 4, pt = cap > 0 && cap < rt / 4 ? cap : rt / 4;
    const C s = {s0, 0};
    for (int j = 0; j < 16; j++) {
        const C sj = {s0 + rs * circle[j].r, rs * circle[j].i};
        C yj[6];
        for (int i = 0; i < 6; i++) yj[i] = y[i];
        if (!follow(chart, form, tol, 1, yj, &s, t0, &sj, t0, ps)) return 0;
        for (int k = 0; k < 16; k++) {
            const C tk = {t0->r + rt * circle[k].r, t0->i + rt * circle[k].i};
            C *v = cy + (16 * j + k) * 6, a[36];
            for (int i = 0; i < 6; i++) v[i] = yj[i];
            if (!follow(chart, form, tol, 1, v, &sj, t0, &sj, &tk, pt)) return 0;
            derivatives(chart, v, sj, tk, a);
            if (inverse(1, 6, (const double *)a, (double *)(cj + (16 * j + k) * 36), form)) return 0;
        }
    }
    for (int w = 0; w < 2; w++) {
        const int n = w ? 36 : 6;
        C *c = w ? cj : cy;
        for (int k = 0; k < 16 * n; k++) fourier16(c + k, 16 * n);
        for (int j = 0; j < 16; j++) for (int i = 0; i < n; i++) fourier16(c + 16 * n * j + i, n);
        for (int k = 0; k < 256 * n; k++) { c[k].r /= 256; c[k].i /= 256; }
    }
    return 1;
}
