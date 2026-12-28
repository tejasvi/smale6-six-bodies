#!/usr/bin/env python3
"""make_one.py MODULE OUT: writes the Lean text of one module of the fold strips into the folder OUT.
RCF1W4<c|q|m><piece>K<set>[part]  leaves with models of order 2, eight a set, ten modules a set: all ten are written.
RCF3W4h<piece>L<leaf>[D]          one leaf with models of order 3, two modules: both are written.
The record files stand packed in data/records (one JSON line a leaf); data/pieces.tsv holds the name that a text prints for its record file, data/leaves_order3.tsv.zst the line of every leaf of order 3 in its record file."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); PARTS = ('D', 'E', 'Y', 'S', 'PL', 'PR', 'PB', 'PT', 'C', '')
def unpack(f): return subprocess.run(['zstd', '-dc', os.path.join(DATA, f)], check=True, capture_output=True).stdout
def row(b, key):
    for l in b.decode().split('\n'):
        if l.startswith(key + '\t'): return l.split('\t')
    sys.exit('no line for %s in the tables' % key)
def run(args, **env):
    e = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1'); e.update(env); p = subprocess.run([sys.executable, '-I', '-B'] + args, env=e, capture_output=True, text=True)
    if p.returncode: sys.exit('the emitter ended with a fault: ' + (p.stderr or p.stdout)[-900:])
def main():
    mod, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True); out = os.path.abspath(out)
    a = re.fullmatch(r'RCF1(W4([cqm])\d{5})K(\d\d)(D|E|Y|S|PL|PR|PB|PT|C|)', mod); b = re.fullmatch(r'RCF3(W4h\d{5})L\d\d(D|)', mod)
    if not (a or b): sys.exit('not a name of this folder: ' + mod)
    with tempfile.TemporaryDirectory() as t:
        if a:
            piece = a.group(1); r = row(open(os.path.join(DATA, 'pieces.tsv'), 'rb').read(), piece); rec = os.path.join(t, r[1]); open(rec, 'wb').write(unpack('records/%s.jsonl.zst' % piece)); q = a.group(2) == 'q'
            env = {'EMIT_ONLY': str(int(a.group(3)))}
            if q: env['EMIT_R2_MIN'] = '1237940039285380274899124224'
            w = os.path.join(t, 'w'); os.mkdir(w)
            run([os.path.join(HERE, 'order2', 'emit_piece.py'), os.path.join(HERE, 'kits', 'kit_lbcq.json' if q else 'kit_lbc.json'), rec, piece, w, os.path.join(t, 's'), os.path.join(t, 'm')], **env); names = [mod[:len(mod) - len(a.group(4))] + x for x in PARTS]
        else:
            top = mod[:-1] if mod.endswith('D') else mod; r = row(unpack('leaves_order3.tsv.zst'), top); rec = os.path.join(t, 'records.jsonl'); open(rec, 'wb').write(unpack('records/%s.jsonl.zst' % b.group(1))); w = os.path.join(t, 'w'); os.mkdir(w)
            run([os.path.join(HERE, 'order3', 'one_leaf.py'), os.path.join(HERE, 'kits', 'kit_lbcq.json'), rec, r[1], top, w], HEAD_FILE=b.group(1) + '.jsonl', HEAD_LINE=r[1], HEAD_DATE='2026-12-22'); names = [top + 'D', top]
        for n in names:
            x = open(os.path.join(w, n + '.lean'), 'rb').read(); p = os.path.join(out, n + '.lean'); open(p + '.part', 'wb').write(x); os.replace(p + '.part', p)
if __name__ == '__main__': main()
