"""ln_fastpatch_v1.py:
  flint    the three big products of ptmc1_base_v1.mul and ptmc1_rb_v1.xmul by python-flint fmpz
  fastdig  ptmc1_rb_v2.digits_of and ln_ptm_v2.coeffs by one to_bytes pass with a carry
  fastmod  ptmc1_base_v1.nmod on operands above 4096 bits by fmpz
Every EVERY-th call (and the first DIGK digit calls) is recomputed with the original; a mismatch exits the process (97 / 98 / 96).
apply(B, RB, RB2, LN) patches the module attributes in place (module-internal calls see the patch too).  Needs python-flint
(box venv_sym python)."""
import os
import sys

EVERY = 1024
DIGK = 4


def _die(code, msg):
    sys.stderr.write(msg + '\n')
    sys.stderr.flush()
    os._exit(code)


def balanced_digits(x, s, L):
    half, full, nb = 1 << (s - 1), 1 << s, s // 8
    bts = (x & ((1 << (s * L)) - 1)).to_bytes(nb * L, 'little')
    out = {}
    carry = 0
    fb = int.from_bytes
    for j in range(L):
        d = fb(bts[j * nb:(j + 1) * nb], 'little') + carry
        if d >= half:
            d -= full
            carry = 1
        else:
            carry = 0
        if d:
            out[j] = d
    return out


def apply(B, RB, RB2, LN):
    try: import flint
    except ImportError: return          # plain integers of Python: the same numbers, slower
    fz = flint.fmpz
    orig_mul, orig_xmul = B.mul, RB.xmul
    orig_dig, orig_coeffs = RB2.digits_of, LN.coeffs
    orig_nmod = B.nmod
    part, cdivN = B.part, B.cdivN
    cnt = [0, 0, 0, 0, 0]

    def mul_flint(ly, a, b):
        a0, a1, b0, b1 = fz(a[0]), fz(a[1]), fz(b[0]), fz(b[1])
        k1 = int(b0 * (a0 + a1))
        k2 = int(a0 * (b1 - b0))
        k3 = int(a1 * (b0 + b1))
        prP, prks, prdrop = part(ly, k1 - k3)
        piP, piks, pidrop = part(ly, k1 + k2)
        T = a[3] * (b[2] + b[3]) + b[3] * a[2]
        nk2 = ly.NK + ly.NK
        m = (prP, piP, cdivN(prks + piks, ly.SC) + nk2, cdivN(prdrop + pidrop + T, ly.SC) + nk2)
        res = (m, (a[2] + 1) * (b[2] + 1) < ly.HALF)
        cnt[0] += 1
        if cnt[0] % EVERY == 1 and orig_mul(ly, a, b) != res:
            _die(97, 'FASTPATCH_MISMATCH mul at call %d' % cnt[0])
        return res

    def xmul_flint(a, b):
        a0, a1, b0, b1 = fz(a[0]), fz(a[1]), fz(b[0]), fz(b[1])
        k1 = b0 * (a0 + a1)
        k2 = a0 * (b1 - b0)
        k3 = a1 * (b0 + b1)
        res = (int(k1 - k3), int(k1 + k2), a[2] * b[2], a[3] * (b[2] + b[3]) + b[3] * a[2])
        cnt[1] += 1
        if cnt[1] % EVERY == 1 and orig_xmul(a, b) != res:
            _die(97, 'FASTPATCH_MISMATCH xmul at call %d' % cnt[1])
        return res

    def digits_fast(ly, x):
        s = ly.s
        if x == 0 or s % 8:
            return orig_dig(ly, x)
        out = balanced_digits(x, s, x.bit_length() // s + 2)
        cnt[2] += 1
        if (cnt[2] <= DIGK or cnt[2] % EVERY == 1) and orig_dig(ly, x) != out:
            _die(98, 'FASTPATCH_MISMATCH digits_of at call %d' % cnt[2])
        return out

    def coeffs_fast(ly, x):
        s = ly.s
        n3 = (2 * ly.d + 1) ** 3
        if s % 8 or x.bit_length() > s * n3 + 2:
            return orig_coeffs(ly, x)
        out = balanced_digits(x, s, n3 + 2)
        if any(j >= n3 for j in out):
            return orig_coeffs(ly, x)
        cnt[3] += 1
        if (cnt[3] <= DIGK or cnt[3] % EVERY == 1) and orig_coeffs(ly, x) != out:
            _die(98, 'FASTPATCH_MISMATCH coeffs at call %d' % cnt[3])
        return out

    def nmod_fast(a, b):
        if b > 0 and a >= 0 and a.bit_length() > 4096:
            r = int(fz(a) % fz(b))
            cnt[4] += 1
            if cnt[4] % EVERY == 1 and orig_nmod(a, b) != r:
                _die(96, 'FASTPATCH_MISMATCH nmod at call %d' % cnt[4])
            return r
        return orig_nmod(a, b)

    B.mul = mul_flint
    RB.xmul = xmul_flint
    RB2.digits_of = digits_fast
    LN.coeffs = coeffs_fast
    B.nmod = nmod_fast
    return cnt
