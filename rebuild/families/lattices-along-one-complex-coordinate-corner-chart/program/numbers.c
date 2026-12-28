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
double _Complex cpow(double _Complex, double _Complex);
/* a^n: repeated squaring, from 100 on the function of the C library (the two libraries that evaluated the equations first did it so) */
static inline C power(C a, int n)
{
    if (n > 99) {
        union { C c; double _Complex z; } u = {a};
        u.z = cpow(u.z, n);
        return u.c;
    }
    C p = num(1);
    for (; n; n >>= 1, a = mul(a, a)) if (n & 1) p = mul(p, a);
    return p;
}
/* a power of the parameter with the slab: a real number (real = 1) is raised by pow of the C library, a complex one as above; so the first program did it */
static inline C slab(C a, int real, int n) { return real ? num(pow(a.r, n)) : power(a, n); }

/* ------------------------------------------------------------------ the six equations and their derivatives by the six unknowns u[0] .. u[5]
   u[0] .. u[4]: the coordinates y0 .. y4, e = y5, the parameter; _st: u[5] = t, m2 = s; _ts: u[5] = s, m2 = t.  The lines were printed by a computer algebra program;
   system.py has the equations in a readable form. */
static void equations_st(const C *u, C m2, int real, C e, C *f)
{
    const C s6 = slab(m2, real, 6), s8 = slab(m2, real, 8), s9 = slab(m2, real, 9), s12 = slab(m2, real, 12), s14 = slab(m2, real, 14), s18 = slab(m2, real, 18);
    const C s20 = slab(m2, real, 20), s21 = slab(m2, real, 21), s24 = slab(m2, real, 24), s26 = slab(m2, real, 26), s27 = slab(m2, real, 27), s30 = slab(m2, real, 30);
    const C s32 = slab(m2, real, 32), s36 = slab(m2, real, 36), s48 = slab(m2, real, 48), y24 = power(u[2], 4), x4 = power(u[5], 4), x6 = power(u[5], 6);
    const C x12 = power(u[5], 12), x18 = power(u[5], 18), x27 = power(u[5], 27), x30 = power(u[5], 30), x36 = power(u[5], 36), x45 = power(u[5], 45);
    const C x49 = power(u[5], 49), x51 = power(u[5], 51), x63 = power(u[5], 63), x72 = power(u[5], 72), x75 = power(u[5], 75), x90 = power(u[5], 90);
    const C x96 = power(u[5], 96), x117 = power(u[5], 117);
    f[0] = add(add(sub(sub(sub(sub(sub(sub(sub(mul(mul(mul(mul(neg(square(e)), s36), x90), square(u[0])), square(u[2])), mul(mul(mul(mul(square(e), s32), x75), square(u[0])), square(u[2]))), mul(mul(mul(mul(mul(num(2), square(e)), s18), x45), square(u[0])), u[2])), mul(mul(mul(mul(square(e), s18), x45), square(u[1])), square(u[2]))), mul(mul(mul(mul(square(e), s14), x30), square(u[0])), u[2])), mul(mul(mul(mul(square(e), s14), x30), square(u[1])), square(u[2]))), mul(square(e), square(u[0]))), mul(mul(square(e), square(u[1])), u[2])), mul(mul(mul(mul(s20, x49), square(u[0])), square(u[1])), square(u[2]))), mul(mul(mul(mul(slab(m2, real, 2), x4), square(u[0])), square(u[1])), u[2]));
    f[1] = add(sub(sub(sub(sub(add(sub(sub(sub(mul(mul(mul(mul(neg(s36), x90), square(u[0])), square(u[2])), square(u[3])), mul(mul(mul(mul(s26, x63), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(s24, x63), u[2]), square(u[3]))), mul(mul(mul(mul(mul(num(2), s18), x45), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(s18, x45), square(u[0])), u[2])), mul(mul(s14, x36), square(u[3]))), mul(mul(mul(s8, x18), square(u[0])), square(u[3]))), mul(mul(s6, x18), square(u[3]))), mul(square(u[0]), square(u[3]))), square(u[0]));
    f[2] = sub(add(sub(sub(mul(mul(mul(s12, x30), u[2]), square(u[4])), mul(mul(s6, x18), square(u[4]))), mul(mul(mul(mul(s6, x12), square(u[1])), square(u[2])), square(u[4]))), mul(mul(square(u[1]), u[2]), square(u[4]))), mul(square(u[1]), u[2]));
    f[3] = add(add(sub(mul(mul(mul(neg(s21), x45), cube(u[0])), u[2]), mul(slab(m2, real, 3), cube(u[0]))), mul(cube(u[1]), u[2])), num(1));
    f[4] = add(add(add(sub(add(add(sub(sub(sub(mul(mul(mul(neg(cube(e)), s18), x45), u[2]), mul(mul(mul(cube(e), s14), x30), u[2])), cube(e)), mul(mul(mul(mul(s27, x63), cube(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(s21, x51), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(s18, x45), cube(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(s9, x18), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(s8, x18), cube(u[1])), u[2]), cube(u[3]))), mul(mul(mul(slab(m2, real, 3), x6), cube(u[0])), cube(u[4]))), mul(mul(cube(u[1]), u[2]), cube(u[3])));
    f[5] = add(sub(sub(add(sub(add(sub(add(sub(sub(add(sub(add(mul(mul(mul(mul(cube(e), s36), x90), square(u[0])), square(u[2])), mul(mul(mul(mul(mul(num(2), cube(e)), s18), x45), square(u[0])), u[2])), mul(mul(mul(mul(cube(e), s14), x30), square(u[1])), square(u[2]))), mul(cube(e), square(u[0]))), mul(mul(mul(mul(mul(s48, x117), square(u[0])), square(u[1])), y24), cube(u[3]))), mul(mul(mul(mul(s36, x96), square(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(s36, x90), square(u[0])), square(u[1])), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s30), x72), square(u[0])), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(s26, x63), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s18), x51), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s18), x45), square(u[0])), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(s12, x27), square(u[0])), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(x6, square(u[0])), cube(u[4]))), mul(mul(mul(square(u[0]), square(u[1])), square(u[2])), cube(u[4])));
}
static void derivatives_st(const C *u, C m2, int real, C e, C *a)
{
    const C s6 = slab(m2, real, 6), s8 = slab(m2, real, 8), s9 = slab(m2, real, 9), s12 = slab(m2, real, 12), s14 = slab(m2, real, 14), s18 = slab(m2, real, 18);
    const C s20 = slab(m2, real, 20), s21 = slab(m2, real, 21), s24 = slab(m2, real, 24), s26 = slab(m2, real, 26), s27 = slab(m2, real, 27), s30 = slab(m2, real, 30);
    const C s32 = slab(m2, real, 32), s36 = slab(m2, real, 36), s48 = slab(m2, real, 48), y24 = power(u[2], 4), x4 = power(u[5], 4), x5 = power(u[5], 5);
    const C x6 = power(u[5], 6), x11 = power(u[5], 11), x12 = power(u[5], 12), x17 = power(u[5], 17), x18 = power(u[5], 18), x26 = power(u[5], 26);
    const C x27 = power(u[5], 27), x29 = power(u[5], 29), x30 = power(u[5], 30), x35 = power(u[5], 35), x36 = power(u[5], 36), x44 = power(u[5], 44);
    const C x45 = power(u[5], 45), x48 = power(u[5], 48), x49 = power(u[5], 49), x50 = power(u[5], 50), x51 = power(u[5], 51), x62 = power(u[5], 62);
    const C x63 = power(u[5], 63), x71 = power(u[5], 71), x72 = power(u[5], 72), x74 = power(u[5], 74), x75 = power(u[5], 75), x89 = power(u[5], 89);
    const C x90 = power(u[5], 90), x95 = power(u[5], 95), x96 = power(u[5], 96), x116 = power(u[5], 116), x117 = power(u[5], 117);
    for (int i = 0; i < 36; i++) a[i] = num(0);
    a[0] = add(add(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), square(e)), s36), x90), u[0]), square(u[2])), mul(mul(mul(mul(mul(num(2), square(e)), s32), x75), u[0]), square(u[2]))), mul(mul(mul(mul(mul(num(4), square(e)), s18), x45), u[0]), u[2])), mul(mul(mul(mul(mul(num(2), square(e)), s14), x30), u[0]), u[2])), mul(mul(num(2), square(e)), u[0])), mul(mul(mul(mul(mul(num(2), s20), x49), u[0]), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(2), slab(m2, real, 2)), x4), u[0]), square(u[1])), u[2]));
    a[1] = add(add(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), square(e)), s18), x45), u[1]), square(u[2])), mul(mul(mul(mul(mul(num(2), square(e)), s14), x30), u[1]), square(u[2]))), mul(mul(mul(num(2), square(e)), u[1]), u[2])), mul(mul(mul(mul(mul(num(2), s20), x49), square(u[0])), u[1]), square(u[2]))), mul(mul(mul(mul(mul(num(2), slab(m2, real, 2)), x4), square(u[0])), u[1]), u[2]));
    a[2] = add(add(sub(sub(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), square(e)), s36), x90), square(u[0])), u[2]), mul(mul(mul(mul(mul(num(2), square(e)), s32), x75), square(u[0])), u[2])), mul(mul(mul(mul(num(2), square(e)), s18), x45), square(u[0]))), mul(mul(mul(mul(mul(num(2), square(e)), s18), x45), square(u[1])), u[2])), mul(mul(mul(square(e), s14), x30), square(u[0]))), mul(mul(mul(mul(mul(num(2), square(e)), s14), x30), square(u[1])), u[2])), mul(square(e), square(u[1]))), mul(mul(mul(mul(mul(num(2), s20), x49), square(u[0])), square(u[1])), u[2])), mul(mul(mul(slab(m2, real, 2), x4), square(u[0])), square(u[1])));
    a[5] = add(add(sub(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(90)), square(e)), s36), x89), square(u[0])), square(u[2])), mul(mul(mul(mul(mul(num(75), square(e)), s32), x74), square(u[0])), square(u[2]))), mul(mul(mul(mul(mul(num(90), square(e)), s18), x44), square(u[0])), u[2])), mul(mul(mul(mul(mul(num(45), square(e)), s18), x44), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(30), square(e)), s14), x29), square(u[0])), u[2])), mul(mul(mul(mul(mul(num(30), square(e)), s14), x29), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(49), s20), x48), square(u[0])), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(4), slab(m2, real, 2)), cube(u[5])), square(u[0])), square(u[1])), u[2]));
    a[6] = add(sub(sub(add(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), s36), x90), u[0]), square(u[2])), square(u[3])), mul(mul(mul(mul(mul(num(2), s26), x63), u[0]), u[2]), square(u[3]))), mul(mul(mul(mul(mul(num(4), s18), x45), u[0]), u[2]), square(u[3]))), mul(mul(mul(mul(num(2), s18), x45), u[0]), u[2])), mul(mul(mul(mul(num(2), s8), x18), u[0]), square(u[3]))), mul(mul(num(2), u[0]), square(u[3]))), mul(num(2), u[0]));
    a[8] = add(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), s36), x90), square(u[0])), u[2]), square(u[3])), mul(mul(mul(s26, x63), square(u[0])), square(u[3]))), mul(mul(s24, x63), square(u[3]))), mul(mul(mul(mul(num(2), s18), x45), square(u[0])), square(u[3]))), mul(mul(s18, x45), square(u[0])));
    a[9] = sub(sub(sub(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), s36), x90), square(u[0])), square(u[2])), u[3]), mul(mul(mul(mul(mul(num(2), s26), x63), square(u[0])), u[2]), u[3])), mul(mul(mul(mul(num(2), s24), x63), u[2]), u[3])), mul(mul(mul(mul(mul(num(4), s18), x45), square(u[0])), u[2]), u[3])), mul(mul(mul(num(2), s14), x36), u[3])), mul(mul(mul(mul(num(2), s8), x18), square(u[0])), u[3])), mul(mul(mul(num(2), s6), x18), u[3])), mul(mul(num(2), square(u[0])), u[3]));
    a[11] = sub(sub(sub(add(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(90)), s36), x89), square(u[0])), square(u[2])), square(u[3])), mul(mul(mul(mul(mul(num(63), s26), x62), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(mul(num(63), s24), x62), u[2]), square(u[3]))), mul(mul(mul(mul(mul(num(90), s18), x44), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(mul(num(45), s18), x44), square(u[0])), u[2])), mul(mul(mul(num(36), s14), x35), square(u[3]))), mul(mul(mul(mul(num(18), s8), x17), square(u[0])), square(u[3]))), mul(mul(mul(num(18), s6), x17), square(u[3])));
    a[13] = sub(add(mul(mul(mul(mul(mul(neg(num(2)), s6), x12), u[1]), square(u[2])), square(u[4])), mul(mul(mul(num(2), u[1]), u[2]), square(u[4]))), mul(mul(num(2), u[1]), u[2]));
    a[14] = sub(add(sub(mul(mul(s12, x30), square(u[4])), mul(mul(mul(mul(mul(num(2), s6), x12), square(u[1])), u[2]), square(u[4]))), mul(square(u[1]), square(u[4]))), square(u[1]));
    a[16] = add(sub(sub(mul(mul(mul(mul(num(2), s12), x30), u[2]), u[4]), mul(mul(mul(num(2), s6), x18), u[4])), mul(mul(mul(mul(mul(num(2), s6), x12), square(u[1])), square(u[2])), u[4])), mul(mul(mul(num(2), square(u[1])), u[2]), u[4]));
    a[17] = sub(sub(mul(mul(mul(mul(num(30), s12), x29), u[2]), square(u[4])), mul(mul(mul(num(18), s6), x17), square(u[4]))), mul(mul(mul(mul(mul(num(12), s6), x11), square(u[1])), square(u[2])), square(u[4])));
    a[18] = sub(mul(mul(mul(mul(neg(num(3)), s21), x45), square(u[0])), u[2]), mul(mul(num(3), slab(m2, real, 3)), square(u[0])));
    a[19] = mul(mul(num(3), square(u[1])), u[2]);
    a[20] = add(mul(mul(neg(s21), x45), cube(u[0])), cube(u[1]));
    a[23] = mul(mul(mul(mul(neg(num(45)), s21), x44), cube(u[0])), u[2]);
    a[24] = add(sub(add(mul(mul(mul(mul(mul(neg(num(3)), s27), x63), square(u[0])), square(u[2])), cube(u[4])), mul(mul(mul(mul(mul(num(3), s21), x51), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(num(3), s9), x18), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(num(3), slab(m2, real, 3)), x6), square(u[0])), cube(u[4])));
    a[25] = add(add(mul(mul(mul(mul(mul(num(3), s18), x45), square(u[1])), square(u[2])), cube(u[3])), mul(mul(mul(mul(mul(num(3), s8), x18), square(u[1])), u[2]), cube(u[3]))), mul(mul(mul(num(3), square(u[1])), u[2]), cube(u[3])));
    a[26] = add(add(sub(add(add(sub(sub(mul(mul(neg(cube(e)), s18), x45), mul(mul(cube(e), s14), x30)), mul(mul(mul(mul(mul(num(2), s27), x63), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(s21, x51), cube(u[0])), cube(u[4]))), mul(mul(mul(mul(mul(num(2), s18), x45), cube(u[1])), u[2]), cube(u[3]))), mul(mul(mul(s9, x18), cube(u[0])), cube(u[4]))), mul(mul(mul(s8, x18), cube(u[1])), cube(u[3]))), mul(cube(u[1]), cube(u[3])));
    a[27] = add(add(mul(mul(mul(mul(mul(num(3), s18), x45), cube(u[1])), square(u[2])), square(u[3])), mul(mul(mul(mul(mul(num(3), s8), x18), cube(u[1])), u[2]), square(u[3]))), mul(mul(mul(num(3), cube(u[1])), u[2]), square(u[3])));
    a[28] = add(sub(add(mul(mul(mul(mul(mul(neg(num(3)), s27), x63), cube(u[0])), square(u[2])), square(u[4])), mul(mul(mul(mul(mul(num(3), s21), x51), cube(u[0])), u[2]), square(u[4]))), mul(mul(mul(mul(mul(num(3), s9), x18), cube(u[0])), u[2]), square(u[4]))), mul(mul(mul(mul(num(3), slab(m2, real, 3)), x6), cube(u[0])), square(u[4])));
    a[29] = add(add(sub(add(add(sub(sub(mul(mul(mul(mul(neg(num(45)), cube(e)), s18), x44), u[2]), mul(mul(mul(mul(num(30), cube(e)), s14), x29), u[2])), mul(mul(mul(mul(mul(num(63), s27), x62), cube(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(num(51), s21), x50), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(num(45), s18), x44), cube(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(18), s9), x17), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(num(18), s8), x17), cube(u[1])), u[2]), cube(u[3]))), mul(mul(mul(mul(num(6), slab(m2, real, 3)), x5), cube(u[0])), cube(u[4])));
    a[30] = add(sub(sub(add(sub(sub(add(sub(sub(add(add(mul(mul(mul(mul(mul(num(2), cube(e)), s36), x90), u[0]), square(u[2])), mul(mul(mul(mul(mul(num(4), cube(e)), s18), x45), u[0]), u[2])), mul(mul(num(2), cube(e)), u[0])), mul(mul(mul(mul(mul(mul(num(2), s48), x117), u[0]), square(u[1])), y24), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s36), x96), u[0]), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s36), x90), u[0]), square(u[1])), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s30), x72), u[0]), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(4), s18), x51), u[0]), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s18), x45), u[0]), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s12), x27), u[0]), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(num(2), x6), u[0]), cube(u[4]))), mul(mul(mul(mul(num(2), u[0]), square(u[1])), square(u[2])), cube(u[4])));
    a[31] = add(sub(add(add(sub(add(sub(mul(mul(mul(mul(mul(neg(num(2)), cube(e)), s14), x30), u[1]), square(u[2])), mul(mul(mul(mul(mul(mul(num(2), s48), x117), square(u[0])), u[1]), y24), cube(u[3]))), mul(mul(mul(mul(mul(mul(num(2), s36), x90), square(u[0])), u[1]), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s30), x72), square(u[0])), u[1]), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s26), x63), u[1]), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(mul(num(4), s18), x45), square(u[0])), u[1]), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s12), x27), square(u[0])), u[1]), square(u[2])), cube(u[3]))), mul(mul(mul(mul(num(2), square(u[0])), u[1]), square(u[2])), cube(u[4])));
    a[32] = add(sub(add(sub(add(sub(add(sub(sub(sub(add(mul(mul(mul(mul(mul(num(2), cube(e)), s36), x90), square(u[0])), u[2]), mul(mul(mul(mul(num(2), cube(e)), s18), x45), square(u[0]))), mul(mul(mul(mul(mul(num(2), cube(e)), s14), x30), square(u[1])), u[2])), mul(mul(mul(mul(mul(mul(num(4), s48), x117), square(u[0])), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s36), x96), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s36), x90), square(u[0])), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(6), s30), x72), square(u[0])), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s26), x63), square(u[1])), u[2]), cube(u[3]))), mul(mul(mul(mul(num(2), s18), x51), square(u[0])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(6), s18), x45), square(u[0])), square(u[1])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s12), x27), square(u[0])), square(u[1])), u[2]), cube(u[3]))), mul(mul(mul(mul(num(2), square(u[0])), square(u[1])), u[2]), cube(u[4])));
    a[33] = sub(add(sub(mul(mul(mul(mul(mul(mul(neg(num(3)), s48), x117), square(u[0])), square(u[1])), y24), square(u[3])), mul(mul(mul(mul(mul(mul(num(6), s30), x72), square(u[0])), square(u[1])), cube(u[2])), square(u[3]))), mul(mul(mul(mul(mul(num(3), s26), x63), square(u[1])), square(u[2])), square(u[3]))), mul(mul(mul(mul(mul(mul(num(3), s12), x27), square(u[0])), square(u[1])), square(u[2])), square(u[3])));
    a[34] = add(sub(add(sub(add(mul(mul(mul(mul(mul(neg(num(3)), s36), x96), square(u[0])), square(u[2])), square(u[4])), mul(mul(mul(mul(mul(mul(num(3), s36), x90), square(u[0])), square(u[1])), y24), square(u[4]))), mul(mul(mul(mul(mul(num(6), s18), x51), square(u[0])), u[2]), square(u[4]))), mul(mul(mul(mul(mul(mul(num(6), s18), x45), square(u[0])), square(u[1])), cube(u[2])), square(u[4]))), mul(mul(mul(num(3), x6), square(u[0])), square(u[4]))), mul(mul(mul(mul(num(3), square(u[0])), square(u[1])), square(u[2])), square(u[4])));
    a[35] = sub(sub(add(sub(add(sub(add(sub(sub(sub(add(mul(mul(mul(mul(mul(num(90), cube(e)), s36), x89), square(u[0])), square(u[2])), mul(mul(mul(mul(mul(num(90), cube(e)), s18), x44), square(u[0])), u[2])), mul(mul(mul(mul(mul(num(30), cube(e)), s14), x29), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(mul(num(117), s48), x116), square(u[0])), square(u[1])), y24), cube(u[3]))), mul(mul(mul(mul(mul(num(96), s36), x95), square(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(90), s36), x89), square(u[0])), square(u[1])), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(144), s30), x71), square(u[0])), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(63), s26), x62), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(102), s18), x50), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(90), s18), x44), square(u[0])), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(27), s12), x26), square(u[0])), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(num(6), x5), square(u[0])), cube(u[4])));
}
static void equations_ts(const C *u, C m2, int real, C e, C *f)
{
    const C s4 = slab(m2, real, 4), s6 = slab(m2, real, 6), s12 = slab(m2, real, 12), s18 = slab(m2, real, 18), s27 = slab(m2, real, 27), s30 = slab(m2, real, 30);
    const C s36 = slab(m2, real, 36), s45 = slab(m2, real, 45), s49 = slab(m2, real, 49), s51 = slab(m2, real, 51), s63 = slab(m2, real, 63), s72 = slab(m2, real, 72);
    const C s75 = slab(m2, real, 75), s90 = slab(m2, real, 90), s96 = slab(m2, real, 96), s117 = slab(m2, real, 117), y24 = power(u[2], 4), x6 = power(u[5], 6);
    const C x8 = power(u[5], 8), x9 = power(u[5], 9), x12 = power(u[5], 12), x14 = power(u[5], 14), x18 = power(u[5], 18), x20 = power(u[5], 20);
    const C x21 = power(u[5], 21), x24 = power(u[5], 24), x26 = power(u[5], 26), x27 = power(u[5], 27), x30 = power(u[5], 30), x32 = power(u[5], 32);
    const C x36 = power(u[5], 36), x48 = power(u[5], 48);
    f[0] = add(add(sub(sub(sub(sub(sub(sub(sub(mul(mul(mul(mul(neg(square(e)), s90), x36), square(u[0])), square(u[2])), mul(mul(mul(mul(square(e), s75), x32), square(u[0])), square(u[2]))), mul(mul(mul(mul(mul(num(2), square(e)), s45), x18), square(u[0])), u[2])), mul(mul(mul(mul(square(e), s45), x18), square(u[1])), square(u[2]))), mul(mul(mul(mul(square(e), s30), x14), square(u[0])), u[2])), mul(mul(mul(mul(square(e), s30), x14), square(u[1])), square(u[2]))), mul(square(e), square(u[0]))), mul(mul(square(e), square(u[1])), u[2])), mul(mul(mul(mul(s49, x20), square(u[0])), square(u[1])), square(u[2]))), mul(mul(mul(mul(s4, square(u[5])), square(u[0])), square(u[1])), u[2]));
    f[1] = add(sub(sub(sub(sub(add(sub(sub(sub(mul(mul(mul(mul(neg(s90), x36), square(u[0])), square(u[2])), square(u[3])), mul(mul(mul(mul(s63, x26), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(s63, x24), u[2]), square(u[3]))), mul(mul(mul(mul(mul(num(2), s45), x18), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(s45, x18), square(u[0])), u[2])), mul(mul(s36, x14), square(u[3]))), mul(mul(mul(s18, x8), square(u[0])), square(u[3]))), mul(mul(s18, x6), square(u[3]))), mul(square(u[0]), square(u[3]))), square(u[0]));
    f[2] = sub(add(sub(sub(mul(mul(mul(s30, x12), u[2]), square(u[4])), mul(mul(s18, x6), square(u[4]))), mul(mul(mul(mul(s12, x6), square(u[1])), square(u[2])), square(u[4]))), mul(mul(square(u[1]), u[2]), square(u[4]))), mul(square(u[1]), u[2]));
    f[3] = add(add(sub(mul(mul(mul(neg(s45), x21), cube(u[0])), u[2]), mul(cube(u[5]), cube(u[0]))), mul(cube(u[1]), u[2])), num(1));
    f[4] = add(add(add(sub(add(add(sub(sub(sub(mul(mul(mul(neg(cube(e)), s45), x18), u[2]), mul(mul(mul(cube(e), s30), x14), u[2])), cube(e)), mul(mul(mul(mul(s63, x27), cube(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(s51, x21), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(s45, x18), cube(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(s18, x9), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(s18, x8), cube(u[1])), u[2]), cube(u[3]))), mul(mul(mul(s6, cube(u[5])), cube(u[0])), cube(u[4]))), mul(mul(cube(u[1]), u[2]), cube(u[3])));
    f[5] = add(sub(sub(add(sub(add(sub(add(sub(sub(add(sub(add(mul(mul(mul(mul(cube(e), s90), x36), square(u[0])), square(u[2])), mul(mul(mul(mul(mul(num(2), cube(e)), s45), x18), square(u[0])), u[2])), mul(mul(mul(mul(cube(e), s30), x14), square(u[1])), square(u[2]))), mul(cube(e), square(u[0]))), mul(mul(mul(mul(mul(s117, x48), square(u[0])), square(u[1])), y24), cube(u[3]))), mul(mul(mul(mul(s96, x36), square(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(s90, x36), square(u[0])), square(u[1])), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s72), x30), square(u[0])), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(s63, x26), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s51), x18), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s45), x18), square(u[0])), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(s27, x12), square(u[0])), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(s6, square(u[0])), cube(u[4]))), mul(mul(mul(square(u[0]), square(u[1])), square(u[2])), cube(u[4])));
}
static void derivatives_ts(const C *u, C m2, int real, C e, C *a)
{
    const C s4 = slab(m2, real, 4), s6 = slab(m2, real, 6), s12 = slab(m2, real, 12), s18 = slab(m2, real, 18), s27 = slab(m2, real, 27), s30 = slab(m2, real, 30);
    const C s36 = slab(m2, real, 36), s45 = slab(m2, real, 45), s49 = slab(m2, real, 49), s51 = slab(m2, real, 51), s63 = slab(m2, real, 63), s72 = slab(m2, real, 72);
    const C s75 = slab(m2, real, 75), s90 = slab(m2, real, 90), s96 = slab(m2, real, 96), s117 = slab(m2, real, 117), y24 = power(u[2], 4), x5 = power(u[5], 5);
    const C x6 = power(u[5], 6), x7 = power(u[5], 7), x8 = power(u[5], 8), x9 = power(u[5], 9), x11 = power(u[5], 11), x12 = power(u[5], 12);
    const C x13 = power(u[5], 13), x14 = power(u[5], 14), x17 = power(u[5], 17), x18 = power(u[5], 18), x19 = power(u[5], 19), x20 = power(u[5], 20);
    const C x21 = power(u[5], 21), x23 = power(u[5], 23), x24 = power(u[5], 24), x25 = power(u[5], 25), x26 = power(u[5], 26), x27 = power(u[5], 27);
    const C x29 = power(u[5], 29), x30 = power(u[5], 30), x31 = power(u[5], 31), x32 = power(u[5], 32), x35 = power(u[5], 35), x36 = power(u[5], 36);
    const C x47 = power(u[5], 47), x48 = power(u[5], 48);
    for (int i = 0; i < 36; i++) a[i] = num(0);
    a[0] = add(add(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), square(e)), s90), x36), u[0]), square(u[2])), mul(mul(mul(mul(mul(num(2), square(e)), s75), x32), u[0]), square(u[2]))), mul(mul(mul(mul(mul(num(4), square(e)), s45), x18), u[0]), u[2])), mul(mul(mul(mul(mul(num(2), square(e)), s30), x14), u[0]), u[2])), mul(mul(num(2), square(e)), u[0])), mul(mul(mul(mul(mul(num(2), s49), x20), u[0]), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(2), s4), square(u[5])), u[0]), square(u[1])), u[2]));
    a[1] = add(add(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), square(e)), s45), x18), u[1]), square(u[2])), mul(mul(mul(mul(mul(num(2), square(e)), s30), x14), u[1]), square(u[2]))), mul(mul(mul(num(2), square(e)), u[1]), u[2])), mul(mul(mul(mul(mul(num(2), s49), x20), square(u[0])), u[1]), square(u[2]))), mul(mul(mul(mul(mul(num(2), s4), square(u[5])), square(u[0])), u[1]), u[2]));
    a[2] = add(add(sub(sub(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), square(e)), s90), x36), square(u[0])), u[2]), mul(mul(mul(mul(mul(num(2), square(e)), s75), x32), square(u[0])), u[2])), mul(mul(mul(mul(num(2), square(e)), s45), x18), square(u[0]))), mul(mul(mul(mul(mul(num(2), square(e)), s45), x18), square(u[1])), u[2])), mul(mul(mul(square(e), s30), x14), square(u[0]))), mul(mul(mul(mul(mul(num(2), square(e)), s30), x14), square(u[1])), u[2])), mul(square(e), square(u[1]))), mul(mul(mul(mul(mul(num(2), s49), x20), square(u[0])), square(u[1])), u[2])), mul(mul(mul(s4, square(u[5])), square(u[0])), square(u[1])));
    a[5] = add(add(sub(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(36)), square(e)), s90), x35), square(u[0])), square(u[2])), mul(mul(mul(mul(mul(num(32), square(e)), s75), x31), square(u[0])), square(u[2]))), mul(mul(mul(mul(mul(num(36), square(e)), s45), x17), square(u[0])), u[2])), mul(mul(mul(mul(mul(num(18), square(e)), s45), x17), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(14), square(e)), s30), x13), square(u[0])), u[2])), mul(mul(mul(mul(mul(num(14), square(e)), s30), x13), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(20), s49), x19), square(u[0])), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(num(2), s4), u[5]), square(u[0])), square(u[1])), u[2]));
    a[6] = add(sub(sub(add(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), s90), x36), u[0]), square(u[2])), square(u[3])), mul(mul(mul(mul(mul(num(2), s63), x26), u[0]), u[2]), square(u[3]))), mul(mul(mul(mul(mul(num(4), s45), x18), u[0]), u[2]), square(u[3]))), mul(mul(mul(mul(num(2), s45), x18), u[0]), u[2])), mul(mul(mul(mul(num(2), s18), x8), u[0]), square(u[3]))), mul(mul(num(2), u[0]), square(u[3]))), mul(num(2), u[0]));
    a[8] = add(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), s90), x36), square(u[0])), u[2]), square(u[3])), mul(mul(mul(s63, x26), square(u[0])), square(u[3]))), mul(mul(s63, x24), square(u[3]))), mul(mul(mul(mul(num(2), s45), x18), square(u[0])), square(u[3]))), mul(mul(s45, x18), square(u[0])));
    a[9] = sub(sub(sub(sub(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(2)), s90), x36), square(u[0])), square(u[2])), u[3]), mul(mul(mul(mul(mul(num(2), s63), x26), square(u[0])), u[2]), u[3])), mul(mul(mul(mul(num(2), s63), x24), u[2]), u[3])), mul(mul(mul(mul(mul(num(4), s45), x18), square(u[0])), u[2]), u[3])), mul(mul(mul(num(2), s36), x14), u[3])), mul(mul(mul(mul(num(2), s18), x8), square(u[0])), u[3])), mul(mul(mul(num(2), s18), x6), u[3])), mul(mul(num(2), square(u[0])), u[3]));
    a[11] = sub(sub(sub(add(sub(sub(sub(mul(mul(mul(mul(mul(neg(num(36)), s90), x35), square(u[0])), square(u[2])), square(u[3])), mul(mul(mul(mul(mul(num(26), s63), x25), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(mul(num(24), s63), x23), u[2]), square(u[3]))), mul(mul(mul(mul(mul(num(36), s45), x17), square(u[0])), u[2]), square(u[3]))), mul(mul(mul(mul(num(18), s45), x17), square(u[0])), u[2])), mul(mul(mul(num(14), s36), x13), square(u[3]))), mul(mul(mul(mul(num(8), s18), x7), square(u[0])), square(u[3]))), mul(mul(mul(num(6), s18), x5), square(u[3])));
    a[13] = sub(add(mul(mul(mul(mul(mul(neg(num(2)), s12), x6), u[1]), square(u[2])), square(u[4])), mul(mul(mul(num(2), u[1]), u[2]), square(u[4]))), mul(mul(num(2), u[1]), u[2]));
    a[14] = sub(add(sub(mul(mul(s30, x12), square(u[4])), mul(mul(mul(mul(mul(num(2), s12), x6), square(u[1])), u[2]), square(u[4]))), mul(square(u[1]), square(u[4]))), square(u[1]));
    a[16] = add(sub(sub(mul(mul(mul(mul(num(2), s30), x12), u[2]), u[4]), mul(mul(mul(num(2), s18), x6), u[4])), mul(mul(mul(mul(mul(num(2), s12), x6), square(u[1])), square(u[2])), u[4])), mul(mul(mul(num(2), square(u[1])), u[2]), u[4]));
    a[17] = sub(sub(mul(mul(mul(mul(num(12), s30), x11), u[2]), square(u[4])), mul(mul(mul(num(6), s18), x5), square(u[4]))), mul(mul(mul(mul(mul(num(6), s12), x5), square(u[1])), square(u[2])), square(u[4])));
    a[18] = sub(mul(mul(mul(mul(neg(num(3)), s45), x21), square(u[0])), u[2]), mul(mul(num(3), cube(u[5])), square(u[0])));
    a[19] = mul(mul(num(3), square(u[1])), u[2]);
    a[20] = add(mul(mul(neg(s45), x21), cube(u[0])), cube(u[1]));
    a[23] = sub(mul(mul(mul(mul(neg(num(21)), s45), x20), cube(u[0])), u[2]), mul(mul(num(3), square(u[5])), cube(u[0])));
    a[24] = add(sub(add(mul(mul(mul(mul(mul(neg(num(3)), s63), x27), square(u[0])), square(u[2])), cube(u[4])), mul(mul(mul(mul(mul(num(3), s51), x21), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(num(3), s18), x9), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(num(3), s6), cube(u[5])), square(u[0])), cube(u[4])));
    a[25] = add(add(mul(mul(mul(mul(mul(num(3), s45), x18), square(u[1])), square(u[2])), cube(u[3])), mul(mul(mul(mul(mul(num(3), s18), x8), square(u[1])), u[2]), cube(u[3]))), mul(mul(mul(num(3), square(u[1])), u[2]), cube(u[3])));
    a[26] = add(add(sub(add(add(sub(sub(mul(mul(neg(cube(e)), s45), x18), mul(mul(cube(e), s30), x14)), mul(mul(mul(mul(mul(num(2), s63), x27), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(s51, x21), cube(u[0])), cube(u[4]))), mul(mul(mul(mul(mul(num(2), s45), x18), cube(u[1])), u[2]), cube(u[3]))), mul(mul(mul(s18, x9), cube(u[0])), cube(u[4]))), mul(mul(mul(s18, x8), cube(u[1])), cube(u[3]))), mul(cube(u[1]), cube(u[3])));
    a[27] = add(add(mul(mul(mul(mul(mul(num(3), s45), x18), cube(u[1])), square(u[2])), square(u[3])), mul(mul(mul(mul(mul(num(3), s18), x8), cube(u[1])), u[2]), square(u[3]))), mul(mul(mul(num(3), cube(u[1])), u[2]), square(u[3])));
    a[28] = add(sub(add(mul(mul(mul(mul(mul(neg(num(3)), s63), x27), cube(u[0])), square(u[2])), square(u[4])), mul(mul(mul(mul(mul(num(3), s51), x21), cube(u[0])), u[2]), square(u[4]))), mul(mul(mul(mul(mul(num(3), s18), x9), cube(u[0])), u[2]), square(u[4]))), mul(mul(mul(mul(num(3), s6), cube(u[5])), cube(u[0])), square(u[4])));
    a[29] = add(add(sub(add(add(sub(sub(mul(mul(mul(mul(neg(num(18)), cube(e)), s45), x17), u[2]), mul(mul(mul(mul(num(14), cube(e)), s30), x13), u[2])), mul(mul(mul(mul(mul(num(27), s63), x26), cube(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(num(21), s51), x20), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(num(18), s45), x17), cube(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(9), s18), x8), cube(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(num(8), s18), x7), cube(u[1])), u[2]), cube(u[3]))), mul(mul(mul(mul(num(3), s6), square(u[5])), cube(u[0])), cube(u[4])));
    a[30] = add(sub(sub(add(sub(sub(add(sub(sub(add(add(mul(mul(mul(mul(mul(num(2), cube(e)), s90), x36), u[0]), square(u[2])), mul(mul(mul(mul(mul(num(4), cube(e)), s45), x18), u[0]), u[2])), mul(mul(num(2), cube(e)), u[0])), mul(mul(mul(mul(mul(mul(num(2), s117), x48), u[0]), square(u[1])), y24), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s96), x36), u[0]), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s90), x36), u[0]), square(u[1])), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s72), x30), u[0]), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(4), s51), x18), u[0]), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s45), x18), u[0]), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s27), x12), u[0]), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(num(2), s6), u[0]), cube(u[4]))), mul(mul(mul(mul(num(2), u[0]), square(u[1])), square(u[2])), cube(u[4])));
    a[31] = add(sub(add(add(sub(add(sub(mul(mul(mul(mul(mul(neg(num(2)), cube(e)), s30), x14), u[1]), square(u[2])), mul(mul(mul(mul(mul(mul(num(2), s117), x48), square(u[0])), u[1]), y24), cube(u[3]))), mul(mul(mul(mul(mul(mul(num(2), s90), x36), square(u[0])), u[1]), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s72), x30), square(u[0])), u[1]), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s63), x26), u[1]), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(mul(num(4), s45), x18), square(u[0])), u[1]), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s27), x12), square(u[0])), u[1]), square(u[2])), cube(u[3]))), mul(mul(mul(mul(num(2), square(u[0])), u[1]), square(u[2])), cube(u[4])));
    a[32] = add(sub(add(sub(add(sub(add(sub(sub(sub(add(mul(mul(mul(mul(mul(num(2), cube(e)), s90), x36), square(u[0])), u[2]), mul(mul(mul(mul(num(2), cube(e)), s45), x18), square(u[0]))), mul(mul(mul(mul(mul(num(2), cube(e)), s30), x14), square(u[1])), u[2])), mul(mul(mul(mul(mul(mul(num(4), s117), x48), square(u[0])), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s96), x36), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(4), s90), x36), square(u[0])), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(6), s72), x30), square(u[0])), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(2), s63), x26), square(u[1])), u[2]), cube(u[3]))), mul(mul(mul(mul(num(2), s51), x18), square(u[0])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(6), s45), x18), square(u[0])), square(u[1])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(2), s27), x12), square(u[0])), square(u[1])), u[2]), cube(u[3]))), mul(mul(mul(mul(num(2), square(u[0])), square(u[1])), u[2]), cube(u[4])));
    a[33] = sub(add(sub(mul(mul(mul(mul(mul(mul(neg(num(3)), s117), x48), square(u[0])), square(u[1])), y24), square(u[3])), mul(mul(mul(mul(mul(mul(num(6), s72), x30), square(u[0])), square(u[1])), cube(u[2])), square(u[3]))), mul(mul(mul(mul(mul(num(3), s63), x26), square(u[1])), square(u[2])), square(u[3]))), mul(mul(mul(mul(mul(mul(num(3), s27), x12), square(u[0])), square(u[1])), square(u[2])), square(u[3])));
    a[34] = add(sub(add(sub(add(mul(mul(mul(mul(mul(neg(num(3)), s96), x36), square(u[0])), square(u[2])), square(u[4])), mul(mul(mul(mul(mul(mul(num(3), s90), x36), square(u[0])), square(u[1])), y24), square(u[4]))), mul(mul(mul(mul(mul(num(6), s51), x18), square(u[0])), u[2]), square(u[4]))), mul(mul(mul(mul(mul(mul(num(6), s45), x18), square(u[0])), square(u[1])), cube(u[2])), square(u[4]))), mul(mul(mul(num(3), s6), square(u[0])), square(u[4]))), mul(mul(mul(mul(num(3), square(u[0])), square(u[1])), square(u[2])), square(u[4])));
    a[35] = sub(add(sub(add(sub(add(sub(sub(sub(add(mul(mul(mul(mul(mul(num(36), cube(e)), s90), x35), square(u[0])), square(u[2])), mul(mul(mul(mul(mul(num(36), cube(e)), s45), x17), square(u[0])), u[2])), mul(mul(mul(mul(mul(num(14), cube(e)), s30), x13), square(u[1])), square(u[2]))), mul(mul(mul(mul(mul(mul(num(48), s117), x47), square(u[0])), square(u[1])), y24), cube(u[3]))), mul(mul(mul(mul(mul(num(36), s96), x35), square(u[0])), square(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(36), s90), x35), square(u[0])), square(u[1])), y24), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(60), s72), x29), square(u[0])), square(u[1])), cube(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(26), s63), x25), square(u[1])), square(u[2])), cube(u[3]))), mul(mul(mul(mul(mul(num(36), s51), x17), square(u[0])), u[2]), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(36), s45), x17), square(u[0])), square(u[1])), cube(u[2])), cube(u[4]))), mul(mul(mul(mul(mul(mul(num(12), s27), x11), square(u[0])), square(u[1])), square(u[2])), cube(u[3])));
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
static void equations(int chart, const C *u, C m2, int real, C e, C *f) { if (chart == 39) equations_st(u, m2, real, e, f); else equations_ts(u, m2, real, e, f); }
static void derivatives(int chart, const C *u, C m2, int real, C e, C *a) { if (chart == 39) derivatives_st(u, m2, real, e, a); else derivatives_ts(u, m2, real, e, a); }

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
int newton(int chart, int form, double tol, C *y, C m2, int real, C e)
{
    for (int n = 0; n < 40; n++) {
        C a[36], f[6];
        double step = 0, size = 0;
        derivatives(chart, y, m2, real, e, a);
        equations(chart, y, m2, real, e, f);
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
/* y followed from (s0, t0) to (s, t) in equal steps not longer than step.  times: a quotient by n is formed as a product with 1 / n;
   real: see slab */
int follow(int chart, int form, double tol, int times, C *y, const C *s0, const C *t0, const C *s, const C *t, double step, int real)
{
    const C ds = sub(*s, *s0), dt = sub(*t, *t0);
    const double p = length(dt), q = length(ds);
    const int n = (int)((p > q ? p : q) / step) + 1;
    const double w = 1. / n;
    for (int k = 1; k <= n; k++) {
        C a = {ds.r * k, ds.i * k}, b = {dt.r * k, dt.i * k};
        if (times) { a.r *= w; a.i *= w; b.r *= w; b.i *= w; } else { a.r /= n; a.i /= n; b.r /= n; b.i /= n; }
        if (!newton(chart, form, tol, y, add(*s0, a), real, add(*t0, b))) return 0;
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
        if (!follow(chart, form, tol, 1, yj, &s, t0, &sj, t0, ps, 0)) return 0;
        for (int k = 0; k < 16; k++) {
            const C tk = {t0->r + rt * circle[k].r, t0->i + rt * circle[k].i};
            C *v = cy + (16 * j + k) * 6, a[36];
            for (int i = 0; i < 6; i++) v[i] = yj[i];
            if (!follow(chart, form, tol, 1, v, &sj, t0, &sj, &tk, pt, 0)) return 0;
            derivatives(chart, v, sj, 0, tk, a);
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
