#!/usr/bin/env python3
"""make_text.py MODULE OUTDIR [narrow|wide]
Writes the Lean text of one module DJPCK.<SET>.R<record>, .U<part> or .J of input 3, curve I.

data/records.jsonl.zst holds one line a record: the numbers of the record (kind, sign, centre, half widths and the eight
polynomials in three parameters with their radii) and the plan of its files: for every box that the rules by masses and
sizes leave, how it is cut and in which file, under which name, every piece stands.
The search (leaf_search.py and the modules beside it) finds for every piece the integers of the text: floating point
finds a candidate, exact integers decide. Given the piece, the result depends on nothing but the arithmetic of the
processor: "narrow" (AVX2) and "wide" (AVX-512, Intel) differ in last digits, and with them the integers found. The record
says for every box which of the two its pieces were searched with (field "arithmetic", one letter a box, n or w); the
search runs once for every kind that occurs in the file, each time in a process of its own, because the kind has to be set
before numpy is loaded. Both can be had on an AMD processor with AVX-512. The third argument puts one kind in the place of
the record's.
Every text made with either kind is a proof of the same statements; only the integers inside differ."""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
HD = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option Elab.async false\n'
WHO = '/-! written by pcf_holes_v1.py (dblJoin1, 2026-12-24): curve I, record %d of %s, the boxes that the rules by masses and sizes leave: no end by both end relations; numbers of the record as in the series, leaf of slimLean1 -/\n'
SETTING = {'n': {'OPENBLAS_CORETYPE': 'Haswell', 'OPENBLAS_L2_SIZE': '512', 'NPY_DISABLE_CPU_FEATURES': 'X86_V4,AVX512_ICL,AVX512_SPR'}, 'w': {'OPENBLAS_L2_SIZE': '2048'}}


def rows(path):
    p = subprocess.Popen(['zstd', '-dcq', path], stdout=subprocess.PIPE, text=True)
    yield from p.stdout


def signed(v): return '⟨%s, %d⟩' % ('true' if v < 0 else 'false', abs(v))
def boolean(v): return 'true' if v else 'false'
def box(c, k): return '⟨%s, %s⟩' % (', '.join(signed(v) for v in c), ', '.join('%d' % v for v in k))


def halves(c, k, a):
    lo, hi, h = list(c), list(c), list(k); h[a] = k[a] // 2; lo[a] -= h[a]; hi[a] += h[a]
    return (tuple(lo), tuple(h)), (tuple(hi), tuple(h))


def base(d): return 'DJPCK.%s.R%d' % (d['set'], d['rec'])


def record_text(d):
    poly = lambda X: '⟨[%s], [%s], %d⟩' % (', '.join(signed(v) for v in X[0]), ', '.join(signed(v) for v in X[1]), X[2])
    return ('import DJPCF.CoreV1\n' + HD + WHO % (d['rec'], d['src']) + 'namespace %s\nopen EBLeaf.Fine EBFront.Fine DJPCF\n' % base(d) +
            'def R (neg : Bool) (P : Pc) : ParP where\n  kd := .%s\n  sg := %s\n  neg := neg\n' % (d['kind'], boolean(d['sign'] > 0)) +
            ''.join('  p%d := %s\n' % (i, signed(v)) for i, v in enumerate(d['pc'])) + ''.join('  h%d := %d\n' % (i, v) for i, v in enumerate(d['h'])) +
            ''.join('  X%d := %s\n' % (i, poly(X)) for i, X in enumerate(d['X'])) + '  P := P\nend %s\n' % base(d))


def pieces(d):
    """every piece in the order of the files: part, name, hole, lift, centre, half widths"""
    out = []
    def go(t, h, lift, c, k):
        if isinstance(t, str): j, nm = t.split(':'); out.append((int(j), nm, h, lift, c, k)); return
        lo, hi = halves(c, k, t[0]); go(t[1], h, lift, *lo); go(t[2], h, lift, *hi)
    for h, (lift, c, k, t) in enumerate(d['holes']): go(t, h, lift, tuple(c), tuple(k))
    return out


def join_text(d):
    b = base(d); m = b + '.J'; parts = sorted({p[0] for p in pieces(d)}); J = []
    for h, (lift, c, k, t) in enumerate(d['holes']):
        n = [0]; neg = boolean(lift < 0)
        def go(t, c, k):
            if isinstance(t, str): j, nm = t.split(':'); return '%s.U%s.%s' % (b, j, nm)
            lo, hi = halves(c, k, t[0]); x = go(t[1], *lo); y = go(t[2], *hi); nm = 'h%dj%d' % (h, n[0]); n[0] += 1
            J.append('theorem %s : NoEndP (R %s %s) := NoEndP.cut %d (by decide +kernel) %s %s\n' % (nm, neg, box(c, k), t[0], x, y)); return nm
        c, k = tuple(c), tuple(k); r = go(t, c, k); J.append('theorem h%d : NoEndP (R %s %s) := %s\n' % (h, neg, box(c, k), r))
    return (''.join('import %s.U%d\n' % (b, j) for j in parts) + HD + WHO % (d['rec'], d['src']) + 'namespace %s\nopen EBLeaf.Fine EBFront.Fine DJPCF %s\n' % (m, b) +
            ''.join(J) + 'end %s\n' % m + ''.join('#print axioms %s.h%d\n' % (m, h) for h in range(len(d['holes']))))


def part_pieces(d, j, letter):
    """the texts of the pieces of part j whose box has this letter: number of the piece -> text"""
    import leaf_search as S
    b = base(d); R = S.RecP({'kind': d['kind'], 'sign': d['sign'], 'pc': d['pc'], 'h': d['h'], 'X': [{'re': X[0], 'im': X[1], 'rad': X[2]} for X in d['X']]}); out = {}
    for i, (jj, nm0, h, lift, c, k) in enumerate(pieces(d)):
        if jj != j or d['arithmetic'][h] != letter: continue
        neg = lift < 0; n = boolean(neg); T = S.search(R, c, k, neg); q = [0]; P = []
        def go(T, c, k, top):
            nm = nm0 if top else '%s_%d' % (nm0, q[0]); q[0] += 1
            if isinstance(T, tuple):
                lo, hi = halves(c, k, T[0]); x = go(T[1], *lo, False); y = go(T[2], *hi, False)
                P.append('theorem %s : NoEndP (R %s %s) := NoEndP.cut %d (by decide +kernel) %s %s\n' % (nm, n, box(c, k), T[0], x, y)); return nm
            P.append(S.leaf_text(nm, n, box(c, k), T)); return nm
        go(T, c, k, True); out[i] = ''.join(P)
    return out


def has_avx512():
    """numpy's own look at this processor"""
    e = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS_', 'NPY_'))}
    c = 'import sys\ntry: from numpy._core._multiarray_umath import __cpu_features__ as f\nexcept ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f\nsys.exit(0 if f.get("X86_V4") or f.get("AVX512F") else 7)'
    return subprocess.run([sys.executable, '-c', c], env=e).returncode != 7


def part_text(d, j):
    mine = [(i, p[1], d['arithmetic'][p[2]]) for i, p in enumerate(pieces(d)) if p[0] == j]; found = {}
    if any(x[2] == 'w' for x in mine) and not has_avx512():
        print('make_text.py: this processor has no AVX-512, and boxes of this file were searched with it: the text would get other last digits than the published sum%s' %
              ('.' if os.environ.get('OTHER_DIGITS') == 'yes' else '. OTHER_DIGITS=yes writes it all the same.'), file=sys.stderr)
        if os.environ.get('OTHER_DIGITS') != 'yes': sys.exit(3)
    for letter in sorted({x[2] for x in mine}):
        e = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS_', 'NPY_'))}
        e.update(SETTING[letter], OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
        r = subprocess.run([sys.executable, '-B', os.path.abspath(__file__), '--pieces', str(j), letter], input=json.dumps(d), stdout=subprocess.PIPE, text=True, env=e)
        if r.returncode: sys.exit('the search has ended with an error')
        found.update({int(i): t for i, t in json.loads(r.stdout).items()})
    b = base(d); m = '%s.U%d' % (b, j); tx = [found[i] for i, _, _ in mine]; names = [nm for _, nm, _ in mine]
    return ('import %s\n' % b + HD + WHO % (d['rec'], d['src']) + 'namespace %s\nopen EBLeaf.Fine EBFront.Fine DJPCF %s\n' % (m, b) + ''.join(tx) + 'end %s\n' % m +
            ''.join('#print axioms %s.%s\n' % (m, x) for x in names))


def main():
    if sys.argv[1] == '--pieces':
        d = json.load(sys.stdin); json.dump(part_pieces(d, int(sys.argv[2]), sys.argv[3]), sys.stdout); return
    mod, out = sys.argv[1:3]; z = re.fullmatch(r'DJPCK\.(\w+)\.R(\d+)(?:\.(J|U(\d+)))?', mod)
    if not z: sys.exit('not a name of this family: ' + mod)
    s, r = z.group(1), int(z.group(2))
    for l in rows(os.path.join(DATA, 'records.jsonl.zst')):
        if l.startswith('{"set": "%s", "rec": %d,' % (s, r)): d = json.loads(l); break
    else: sys.exit('no such record')
    if len(sys.argv) > 3: d['arithmetic'] = {'narrow': 'n', 'wide': 'w'}[sys.argv[3]] * len(d['holes'])
    t = record_text(d) if z.group(3) is None else join_text(d) if z.group(3) == 'J' else part_text(d, int(z.group(4)))
    f = os.path.join(out, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(t)


if __name__ == '__main__':
    sys.path.insert(0, HERE); main()
