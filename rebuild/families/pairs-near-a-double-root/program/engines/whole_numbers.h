/* whole_numbers.h: long whole numbers for kpcore.cpp, with the names of the library GMP (only the functions that are called); the functions stand in whole_numbers.c */
#pragma once
typedef struct { int room, size; unsigned long *limb; } whole_number;          /* the sign is the sign of size */
typedef whole_number mpz_t[1]; typedef whole_number *mpz_ptr; typedef const whole_number *mpz_srcptr;
#define mpz_init __gmpz_init
#define mpz_clear __gmpz_clear
#define mpz_set __gmpz_set
#define mpz_init_set __gmpz_init_set
#define mpz_set_ui __gmpz_set_ui
#define mpz_add __gmpz_add
#define mpz_sub __gmpz_sub
#define mpz_add_ui __gmpz_add_ui
#define mpz_mul __gmpz_mul
#define mpz_addmul __gmpz_addmul
#define mpz_submul __gmpz_submul
#define mpz_mul_2exp __gmpz_mul_2exp
#define mpz_fdiv_q_2exp __gmpz_fdiv_q_2exp
#define mpz_cdiv_q_2exp __gmpz_cdiv_q_2exp
#define mpz_cmp __gmpz_cmp
#define mpz_get_d __gmpz_get_d
#define mpz_set_d __gmpz_set_d
#define mpz_set_str __gmpz_set_str
#define mpz_get_str __gmpz_get_str
extern "C" {
void mpz_init(mpz_ptr); void mpz_clear(mpz_ptr); void mpz_set(mpz_ptr, mpz_srcptr); void mpz_init_set(mpz_ptr, mpz_srcptr); void mpz_set_ui(mpz_ptr, unsigned long);
void mpz_add(mpz_ptr, mpz_srcptr, mpz_srcptr); void mpz_sub(mpz_ptr, mpz_srcptr, mpz_srcptr); void mpz_add_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_mul(mpz_ptr, mpz_srcptr, mpz_srcptr); void mpz_addmul(mpz_ptr, mpz_srcptr, mpz_srcptr); void mpz_submul(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_mul_2exp(mpz_ptr, mpz_srcptr, unsigned long); void mpz_fdiv_q_2exp(mpz_ptr, mpz_srcptr, unsigned long); void mpz_cdiv_q_2exp(mpz_ptr, mpz_srcptr, unsigned long);
int mpz_cmp(mpz_srcptr, mpz_srcptr); double mpz_get_d(mpz_srcptr); void mpz_set_d(mpz_ptr, double); int mpz_set_str(mpz_ptr, const char *, int); char *mpz_get_str(char *, int, mpz_srcptr);
}
static inline int mpz_sgn(mpz_srcptr a) { return a->size < 0 ? -1 : a->size > 0; }
static inline void mpz_abs(mpz_ptr r, mpz_srcptr a) { if (r != a) mpz_set(r, a); if (r->size < 0) r->size = -r->size; }
static inline void mpz_neg(mpz_ptr r, mpz_srcptr a) { if (r != a) mpz_set(r, a); r->size = -r->size; }
