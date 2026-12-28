"""make_piece.py MODULE OUT: makes all texts of the piece to which MODULE belongs and writes them under OUT.

A piece is a box in (w, q, t) with 120 roots of the equations of five kinds (PNa, PNb, PNeP, PNeM, PNf). Its line in data/pieces.tsv holds
  name | form | w0 w1 q0 q1 t0 t1 | set of start points | records a file | smallest radius of the common tube |
  radius and measured number of the text PieceW, or - | processor setting
data/starts.json holds the sets of start points: 120 points each, a point = kind, number, real and imaginary parts of its seven unknowns. Newton
steps lead from a start point to the root at the centre of the box; everything else is computed from the root and the box.
Forms: 2A, 2B, 2C = second order records (the common tube constant; moving with t; also with a lower bound of w); 4A = first form with fourth
order records; 4B = its records in the texts of the later form; 4D, 4E = later forms; 4F = 4E with two inverted unknowns.
The last digits of small linear systems, inverses and products depend on the processor on which numpy does them. fixed_linear.py does them in
fixed steps, the same on every processor: setting 512 = as on processors with AVX-512, 256 = as on those with AVX2 only."""
import os
import sys
import json
import multiprocessing
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.set_int_max_str_digits(0)
SC = 2 ** 80
np = None
STATE = {}


def load(setting):
    """choose the kind of last digits (fixed_linear.py reads DIGITS) and load numpy"""
    global np
    os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', DIGITS='d' if setting == '512' else 'h')
    import numpy
    np = numpy


def number(s):
    a = s.split('/')
    return int(a[0]) / int(a[1]) if len(a) > 1 else float(a[0])


def boxes2(box):
    """the parameter boxes of the records of a second order piece: (w^6, q^6, t) for the first four kinds, (w^2, q^2, t) for PNf; q and t outward to 1/16384"""
    w0, w1, q0, q1, t0, t1 = box
    D = 16384

    def down(x):
        return Fraction(int(x * D), D)

    def up(x):
        v = int(x * D)
        return Fraction(v + 1 if v < x * D else v, D)
    out = []
    for e in (6, 2):
        lo = [Fraction(w0) ** e, down(number(q0) ** e), down(number(t0))]
        hi = [Fraction(w1) ** e, up(number(q1) ** e), up(number(t1))]
        out.append((np.array([float((a + b) / 2) for a, b in zip(lo, hi)]), np.array([float((b - a) / 2) for a, b in zip(lo, hi)])))
    return out


def tube_job(job):
    import tube
    i, key, idx, start = job
    if key not in STATE:
        STATE[key] = tube.Kind(STATE['TR']['kinds'][key], 3, 7, STATE.setdefault('H', {}))
    kind = STATE[key]
    pc, h = STATE['boxes'][1 if key == 'PNf' else 0]
    z0, _ = kind.newton(pc, np.array([complex(start[2 * j], start[2 * j + 1]) for j in range(7)]), 40)
    D, _ = tube.make_record(kind, pc, h, z0, 1e-6)
    ok = tube.tune_perron(D, kind.S)[0]
    kill = None
    if ok:
        for kid in tube.kill_order(kind, pc, z0):
            if tube.posT(D, kind.kills[kid])[0]:
                kill = kid
                break
    assert ok and kill, ('record does not pass', i)
    r = {f: D[f] for f in ('k', 'n', 'pc', 'h', 'cR', 'cI', 'V', 'rR', 'rI', 'Y', 'Y1')}
    r.update(key=key, idx=idx, kill=kill)
    return r


def order4_job(job):
    i, key, idx, start = job
    r = STATE['rec4'].records(STATE['TR'], key, [(idx, [(start[2 * j], start[2 * j + 1]) for j in range(7)])], STATE['box'])[0]
    assert r['good'], ('record does not pass', i, r.get('error'))
    return r


def wide_text(mod, ud, piece, radius, lhs):
    """PieceW: the same piece with a larger radius of its common tube"""
    import re
    blk = re.search(r'noncomputable def U : KDataA where\n(.*?)\n\n', ud, re.S).group(1)
    r0 = int(re.search(r'\n  rR := fun j => \(\[\((\d+)\)\]\)', blk).group(1)) / SC
    r1 = int(Fraction(radius).limit_denominator(10 ** 6) * SC)
    b2 = []
    for ln in blk.split('\n'):
        for f in ('rR', 'rI'):
            if ln.startswith('  %s := ' % f):
                ln = '  %s := fun j => ([(%d)]).getD j 0' % (f, r1)
        b2.append(ln)
    t = re.search(r'(noncomputable def piece : RGK1\.D3G\.PieceC \(D3ASM1\.Core\.LeadCoreSU 1\) :=\n.*?)\n\n', piece, re.S).group(1)
    t = t.replace('noncomputable def piece :', 'noncomputable def pieceW :', 1).replace('pieceNR5kT (', 'NPAL1.FNRW.pieceNR5kTW (', 1)
    t = t.replace('\n    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU', '\n    U U2 (by decide +kernel) U2_ok (by decide +kernel) rfl rfl aU', 1)
    t = re.sub(r'(\n    \(by decide \+kernel\) \(by decide \+kernel\) \(by decide \+kernel\) \(by decide \+kernel\) )(-?\d+ -?\d+ \(by decide\))',
               lambda m: m.group(1) + 'rfl rfl rfl rfl rfl ' + m.group(2), t, count=1)
    L = ['import %s.Piece' % mod, 'import NPAL1.PieceUWideV1', '', 'set_option autoImplicit false', 'set_option maxHeartbeats 0',
         'set_option Elab.async false', '',
         '/-! # %s.PieceW (npaLean1 npa_widen_u_v1): the piece with its U radius widened from %.4f to %.4f (same records, '
         'NPAL1.FNRW.pieceNR5kTW) for the route router check (largest left side %.4f) -/' % (mod, r0, radius, lhs), '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', '',
         'noncomputable def U2 : KDataA where'] + b2 + ['', 'theorem U2_ok : U2.kcheckA = true := by decide +kernel', '', t, '',
                                                         'end %s' % mod, '', '#print axioms %s.pieceW' % mod, '']
    return '\n'.join(L)


def earlier_text(d):
    """form 2B: the numbers of form 2C with w0 = 0, the names of the earlier statements"""
    for f in ('UD', 'R0', 'R1', 'R2', 'R3', 'Piece'):
        t = open('%s/%s.lean' % (d, f)).read().replace('npa_emit_piece_v5', 'npa_emit_piece_v4').replace('\nnoncomputable def ', '\ndef ')
        if f == 'UD':
            t = t.replace('import NPAL1.PieceNR5V1\n', 'import NPAL1.PieceNR4V1\n')
        if f == 'Piece':
            t = t.replace('(v5: KillK all keys, T-affine U, lower w bound) over w [0, ', '(v4: KillK all keys, T-affine U) over w (0, ')
            t = t.replace('\ndef piece :', '\nnoncomputable def piece :').replace('  pieceNR5kT (0 : ℚ) ', '  pieceNR4kT ')
        open('%s/%s.lean' % (d, f), 'w').write(t)


def main():
    mod, out = sys.argv[1], sys.argv[2]
    data = os.environ.get('DATA', os.path.join(HERE, '..', 'data'))
    piece = mod.rpartition('.')[0]
    row = None
    for l in open(os.path.join(data, 'pieces.tsv')):
        if l.startswith(piece + '\t'):
            row = l.rstrip('\n').split('\t')
    assert row, 'no such piece'
    name, form, box, starts, batch, rmin, wide, setting = row
    load(setting)
    box = box.split(' ')
    jobs = [(i, k, n, z) for i, (k, n, z) in enumerate(json.load(open(os.path.join(data, 'starts.json')))[starts])]
    STATE['TR'] = json.load(open(os.path.join(data, 'equations_inverted.json' if form == '4F' else 'equations.json')))
    lanes = int(os.environ.get('LANES', min(8, os.cpu_count() or 1)))
    if form[0] == '2':
        import piece2
        import piece2first
        STATE['boxes'] = boxes2(box)
        job = tube_job
    else:
        import piece4
        piece4.CANON, piece4.RECT2, piece4.FULLU = form in ('4C', '4D', '4E', '4F'), form in ('4D', '4E', '4F'), form in ('4E', '4F')
        import piece4first
        import piece4inv
        STATE['mod4'] = {'4A': piece4first, '4F': piece4inv}.get(form, piece4)
        STATE['rec4'] = piece4first if form == '4B' else STATE['mod4']
        STATE['box'] = [Fraction(x) for x in box]
        job = order4_job
    with multiprocessing.get_context('fork').Pool(lanes) as p:
        recs = p.map(job, jobs, chunksize=1)
    b = [Fraction(x) for x in box]
    if form == '2A':
        piece2first.write_piece(STATE['TR'], recs, b, out, piece, float(rmin))
    elif form[0] == '2':
        piece2.write_piece(STATE['TR'], recs, b, out, piece, float(rmin))
        if form == '2B':
            earlier_text(os.path.join(out, *piece.split('.')))
        if wide != '-':
            d = os.path.join(out, *piece.split('.'))
            x = [float(a) for a in wide.split(' ')]
            t = wide_text(piece, open(d + '/UD.lean').read(), open(d + '/Piece.lean').read(), x[0], x[1])
            open(d + '/PieceW.lean', 'w').write(t)
    else:
        STATE['mod4'].write_piece(STATE['TR'], recs, b, out, piece, float(rmin), int(batch))


if __name__ == '__main__':
    main()
