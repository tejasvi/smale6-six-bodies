#!/usr/bin/env python3
"""make_text.py MODULE OUTDIR [setting]
Writes the Lean texts of one box of input 25, label MM, eight files at once (UD, B0 .. B5, Piece): NPAMMF2.KTBN1W<k>.P<p>.* and KTBN2W.. (the band), NPAMM1.PKN1W<k>.P<p>.*, PKN2W.., PQN1W.., PQN2W.. (the near part).

A box is a range of three real parameters w, q, t. On it the equations have 120 classes of solutions in five kinds (PNa, PNb, PNeP, PNeM, PNf). data/cells.tsv.zst says for every box: name, slot, the six ends as fractions,
edition of the texts, least radius, setting. data/starts holds the 120 solutions at some parameter values, data/equations.json.zst the equations and tests. From this alone the program follows the solutions to the middle of
the box, computes slopes, second order terms and radii of all 120 records and the tests that exclude them, and writes the texts.
Setting: the last digits of numpy's small linear systems, inverses and products depend on the kind of processor. The texts were written on two kinds, A = with AVX-512 and H = with AVX2 only, and the table
says which. fixed_linear.py takes these steps one by one as each kind does, so every processor gives the same text; another letter gives other last digits and an equally good proof."""
import json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
SETTING = {'A': 'd', 'H': 'h'}      # the names of the two kinds in fixed_linear.py
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
BAND = ['--k3', '--kmask', '--rekill', '--mag2', '--tie6', '--canonE']; FULL = ['--k3', '--kmask', '--mag2', '--ufull', '--tie6', '--rectP2', '--canonE']
# the editions of the texts: switches for the records, switches for the texts, and whether UD names the first version of the writer in its head
EDITION = {'2': (['--k3', '--mag2', '--canonE'], BAND, True), '5': (['--k3', '--mag2', '--canonE'], BAND + ['--rectP2', '--ufull'], False),
           'a': ([], ['--k3', '--kmask', '--mag2', '--canonE'], True), 'b': ([], ['--k3', '--kmask', '--mag2'], True), 'c': (FULL, FULL, False)}


def rows(path):
    p = subprocess.Popen(['zstd', '-dcq', path], stdout=subprocess.PIPE, text=True)
    yield from p.stdout


def main():
    mod, out = sys.argv[1:3]; z = re.fullmatch(r'(NPAMMF2\.KTBN[12]W\w+\.P\w+|NPAMM1\.P[KQ]N[12]W\w+\.P\w+)\.(UD|B[0-5]|Piece)', mod)
    if not z: sys.exit('not a name of this family: ' + mod)
    cell = z.group(1)
    for l in rows(os.path.join(DATA, 'cells.tsv.zst')):
        a = l.rstrip('\n').split('\t')
        if a[0] == cell: break
    else: sys.exit('no such box')
    slot, box, radius, kind = a[1], a[2:8], a[9], sys.argv[3] if len(sys.argv) > 3 else a[10]; for_records, for_texts, first = EDITION[a[8]]
    e = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS_', 'NPY_'))}
    e.update(DIGITS=SETTING[kind], OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    with tempfile.TemporaryDirectory() as t:
        eq = os.path.join(t, 'equations.json'); subprocess.run(['zstd', '-dq', os.path.join(DATA, 'equations.json.zst'), '-o', eq], check=True); s = os.path.join(t, 'starts'); os.makedirs(s)
        for f in os.listdir(os.path.join(DATA, 'starts')):
            if f.startswith('seedsMM_%s_' % slot): subprocess.run(['zstd', '-dq', os.path.join(DATA, 'starts', f), '-o', os.path.join(s, f[:-4])], check=True)

        def run(*args):
            r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'kt4run_v1.py'), os.path.join(HERE, 'npamm_kt4_emit_v5.py')] + list(args), env=e, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if r.returncode: sys.exit('not written: ' + r.stdout[-800:])
        rec = [os.path.join(t, k + '.jsonl') for k in KEYS]
        for k, f in zip(KEYS, rec): run('recs', eq, s, slot, *box, k, f, *for_records)
        run('emit', eq, *box, os.path.join(t, 'out'), cell, radius, '20', *rec, *for_texts)
        d = cell.replace('.', os.sep); os.makedirs(os.path.join(out, d), exist_ok=True)
        for n in ['UD', 'Piece'] + ['B%d' % i for i in range(6)]:
            x = open(os.path.join(t, 'out', d, n + '.lean'), encoding='utf-8').read()
            if first and n == 'UD': x = x.replace('npamm_kt4_emit_v4)', 'npamm_kt4_emit_v2)', 1)   # the first edition named itself so
            open(os.path.join(out, d, n + '.lean'), 'w', encoding='utf-8').write(x)


if __name__ == '__main__': main()
