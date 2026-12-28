/* cpuid_zen5.c: only for the SEARCH program, never for the Lean kernel.
   GMP's fat build knows AMD families up to 0x19; Zen 5 (0x1A) falls back to the generic routines. This replaces the function of the library that asks the processor, and reports 0x19 for 0x1A, so that the zen routines are taken. */
static void ask(unsigned id, unsigned *a, unsigned *b, unsigned *c, unsigned *d) { __asm__ volatile("cpuid" : "=a"(*a), "=b"(*b), "=c"(*c), "=d"(*d) : "a"(id), "c"(0)); }
long __gmpn_cpuid(char *dst, int id) {
  unsigned a, b, c, d; ask((unsigned)id, &a, &b, &c, &d);
  ((unsigned *)dst)[0] = b; ((unsigned *)dst)[1] = d; ((unsigned *)dst)[2] = c;
  if (id == 1) { unsigned a0, b0, c0, d0; ask(0, &a0, &b0, &c0, &d0);
    if (b0 == 0x68747541u && ((a >> 8) & 15) + ((a >> 20) & 255) == 0x1A) a -= 1u << 20; }
  return (long)a;
}
