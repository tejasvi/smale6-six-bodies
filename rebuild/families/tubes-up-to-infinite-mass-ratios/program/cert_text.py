"""The text of a module out of the numbers of its certificates.
numbers.c gives doubles; a whole number of the text is a double times 2^64 (2^32 for the approximate inverse), rounded to the nearest whole number (ties to even). The 84 coefficients of one
part of a centre polynomial stand in one long number: field k holds 2 |v| + (1 if v < 0), 96 bits wide for the degrees 0 and 1, else 80; the 4 coefficients of an entry of the inverse, 64 bits each."""
import struct
S64, S32 = 2.0 ** 64, 2.0 ** 32; REC = 148 + 8 * (6 + 20 + 4 + 2 * 840 + 2 * 400); OFF = [96 * k for k in range(4)] + [384 + 80 * k for k in range(80)]
def field(v, off): return ((-v << 1 | 1) if v < 0 else v << 1) << off
def lst(v): return '[%s]' % ', '.join(map(str, v))
def records(f):
    """the certificates out of the output of numbers.c, one after the other"""
    while True:
        b = f.read(REC)
        if not b: return
        if len(b) != REC: raise SystemExit('the output of the number program ends too early')
        h = struct.unpack_from('<37i', b); yield h, struct.unpack_from('<%dd' % ((REC - 148) // 8), b, 148)
def certificate(h, d, g, rho, radii, version, change=None):
    """the lines of one certificate; g = the nine powers of the chart, rho = its three constants, radii = 10 radii and 10 bounds out of the table;
    change = {place: whole number to add} for the few certificates whose last digits come from another search (places 0 .. 1679 the coefficients of the polynomials, then those of the inverse)"""
    w = lambda x: round(x * S64); al, be, uc, lam, c, y = d[:3], d[3:6], d[6:26], d[26:30], d[30:1710], d[1710:2510]; u = []; ys = []
    more = change.get if change else lambda i, z: 0
    for j in range(10):
        for part in (0, 1): u.append(sum(field(round(c[20 * k + 2 * j + part] * S64) + more(20 * k + 2 * j + part, 0), OFF[k]) for k in range(84)))
    for e in range(100):
        for part in (0, 1): ys.append(sum(field(round(y[8 * e + 2 * m + part] * S32) + more(1680 + 8 * e + 2 * m + part, 0), 64 * m) for m in range(4)))
    L = [('G', lst(g)), ('E', lst(h[1:31])), ('rhoC', lst(rho)), ('ucR', lst([w(x) for x in uc[0::2]])), ('ucI', lst([w(x) for x in uc[1::2]])), ('xA', lst([w(x) for x in al])),
         ('xB', lst([w(x) for x in be])), ('lam', lst([w(x) for x in lam])), ('rd', lst(radii[:10])), ('ell', lst(radii[10:])), ('degUsed', '6'), ('uPolys', lst(u)), ('ys', lst(ys))]
    return ['  %s := %s' % x for x in L] + (['  kP := %s' % lst(h[31:37])] if version == 2 else [])
def text(module, name, shown, head, version, certs):
    """certs = [(node, lines)]; name = package.solution, shown = the name of the solution in the comment"""
    imp, ty, chk = ('NKDSharp.CheckV2', 'NKDSharp.V2.NKCert2', 'NKDSharp.V2.checkNK2') if version == 2 else ('NKDSharp.CheckV1', 'NKDSharp.V1.NKCert', 'NKDSharp.V1.checkNK')
    S = ['import ' + imp, '', 'set_option autoImplicit false', '', head.replace('MODULE', module).replace('COUNT', str(len(certs))).replace('SOLUTION', shown).replace('VERSION', str(version)), '']
    for n, lines in certs:
        q = '%s.n%d' % (name, n); S += ['namespace ' + q, 'noncomputable def cert : %s where' % ty] + lines + ['theorem cert_ok : %s cert = true := by decide +kernel' % chk, 'end ' + q, '']
    return '\n'.join(S + ['#print axioms %s.n%d.cert_ok' % (name, n) for n, _ in certs]) + '\n'
