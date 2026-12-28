#!/usr/bin/env python3
"""make_text.py MODULE OUTDIR [setting]
Writes the Lean texts of one box of the far part of input 25: NPAMMF2E, NPAMMF2Y, NPAMMF2C or NPAMMF2P .<box>.<part>, eight files at once (LU, UD, L0 .. L4, Piece).

A box is a range of three real parameters. On it the equations have 120 classes of solutions. data/cells.tsv.zst says for every box: package, name, starting point, the six ends as fractions, setting,
edition of the program, padding. data/starts.jsonl.zst holds for every starting point the 120 solutions there. From this alone the program follows the solutions to the middle of the box, computes
polynomials, slopes and radii of all 120 records and the tests that exclude them, and writes the texts.
Setting: the last digits of numpy's small linear systems, inverses and products depend on the kind of processor. The texts were written on two kinds, A = with AVX-512 and H = with AVX2 only, and the
table says which. fixed_linear.py takes these steps one by one as each kind does, so every processor gives the same text; another letter gives other last digits and an equally good proof."""
import json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
SETTING = {'A': 'd', 'H': 'h'}      # the names of the two kinds in fixed_linear.py
# edition -> program, table for the records, table for the texts, table of the leaves
C0 = {'mm3': ('npa_kt4_emit_fconemm_v3.py', 'c0_mm_3.json', 'c0_mm_3.json', 'leaf_mm.json'), 'mm4': ('npa_kt4_emit_fconemm_v4.py', 'c0_mm_4.json', 'c0_mm_4.json', 'leaf_mm.json'),
      'mm5': ('npa_kt4_emit_fconemm_v5.py', 'c0_mm_5.json', 'c0_mm_5.json', 'leaf_mm.json'), 'PM': ('npa_kt4_emit_fconepm_v2.py', 'c0_pm_records.json', 'c0_pm_texts.json', 'leaf_pm.json'),
      'MP': ('npa_kt4_emit_fconepm_v2.py', 'c0_mp_records.json', 'c0_mp_texts.json', 'leaf_mp.json')}


def rows(path):
    p = subprocess.Popen(['zstd', '-dcq', path], stdout=subprocess.PIPE, text=True)
    yield from p.stdout


def main():
    mod, out = sys.argv[1:3]; z = re.fullmatch(r'(NPAMMF2[EYCP])\.(\w+)\.(LU|UD|L[0-4]|Piece)', mod)
    if not z: sys.exit('not a name of this family: ' + mod)
    pkg, cell = z.group(1), z.group(2)
    for l in rows(os.path.join(DATA, 'cells.tsv.zst')):
        a = l.rstrip('\n').split('\t')
        if a[0] == pkg and a[1] == cell: break
    else: sys.exit('no such box')
    start, box, kind, edition, pad = a[2], a[3:9], sys.argv[3] if len(sys.argv) > 3 else a[9], a[10], a[11]
    for l in rows(os.path.join(DATA, 'starts.jsonl.zst')):
        if l.startswith('{"start": "%s",' % start): break
    else: sys.exit('no such starting point')
    e = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS_', 'NPY_', 'K4', 'RECTPAD', 'UMIN'))}
    e.update(DIGITS=SETTING[kind], OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    with tempfile.TemporaryDirectory() as t:
        tx = os.path.join(t, 'out'); f = os.path.join(t, 'start.json'); open(f, 'w').write(l)

        def run(prog, *args):
            r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'kt4run_v1.py'), os.path.join(HERE, prog)] + list(args), env=e, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if r.returncode: sys.exit('not written: ' + r.stdout[-800:])
        if edition in ('v1', 'v2'):
            e.update(K4K3='1', K4NOKILL='1'); run('emit_c18fmm_%s.py' % edition, 'MM', f, *box, tx, pkg + '.' + cell)
        else:
            prog, g1, g2, leaf = C0[edition]
            for x in {g1, g2, leaf}: subprocess.run(['zstd', '-dq', os.path.join(DATA, x + '.zst'), '-o', os.path.join(t, x)], check=True)
            e.update(SLOT=cell.split('_')[2], LEAF_ROUTER=os.path.join(t, leaf))
            if edition in ('PM', 'MP'): e.update(LAB=edition, K4K3='1')
            if pad == '1': e['RECTPAD'] = str(2 ** 40)
            rec = os.path.join(t, 'records.jsonl')
            run(prog, 'recs', os.path.join(t, g1), f, *box, rec); run(prog, 'emit', os.path.join(t, g2), *box, tx, pkg + '.' + cell, '24', rec)
        d = os.path.join(pkg, cell); os.makedirs(os.path.join(out, d), exist_ok=True)
        for n in ('LU', 'UD', 'L0', 'L1', 'L2', 'L3', 'L4', 'Piece'): shutil.copyfile(os.path.join(tx, d, n + '.lean'), os.path.join(out, d, n + '.lean'))


if __name__ == '__main__': main()
