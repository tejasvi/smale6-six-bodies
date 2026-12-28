#!/usr/bin/env python3
"""write.py MODULE OUT [OUT_ALL]: writes the Lean text of MODULE to OUT/<its path>.lean, out of the finished certificates in data/.

What happens, in this order:
  1. data/files.tsv names for every file the lift file it belongs to and the last pass of words; data/lifts.tsv names for this lift file the package number, the number inside the package, the block of data, the form of the
     cut, the pass of words before the cut, the edition of the writer (a, b, c or d) and the length of the parts in estimated seconds.
  2. the certificates of the lift file are taken out of data/certificates/<block>.jsonl.xz (one line a lift file: the records of the parent certificates and one entry a lift with all its pieces).
  3. finished/write_lifts_a.py or finished/write_lifts_b.py prints the text (two editions of one program: other names for a parent with wider radii, other lengths of the lists), finished/words_first.py puts the word for the computed proofs, and the number inside the package is set.
  4. a long file is cut by finished/cut_long.py into parts G..P01, G..P02, .. and the file G.. that joins them.
  5. finished/words_second.py puts another word for some of the computed proofs (four editions; for some files one pass runs before the cut and another one after it).
Then the SHA-256 of the text is held against data/files.tsv; if it is another one, the program says so and ends with code 1.
With a third argument all files of the same lift file are written, not only MODULE. Needs Python 3.9 or newer with numpy and mpmath; no network. If faster.sh has compiled the two C sources, long products are computed there (same integers), otherwise in Python."""
import contextlib
import hashlib
import importlib.util
import io
import json
import lzma
import os
import re
import subprocess
import sys
import tempfile

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); F = H + '/program/finished'; LIB = H + '/program/lib'; D = H + '/data'
ENV = dict(os.environ, LIBROOT=LIB, VM_TOOLS=F, K1_EMIT10=F + '/k1_emit_v10.py', K1_KIT=LIB + '/part16/k1kit_v7', K1_SW3=F + '/k1_emit_sw3.py', VM_PREFIX='SMKC', VM_CHUNK='c', VM_COST='1e12', VM_MAX='1000000', VM_HOURS='1e9', VM_LIFTS='1000000',
           K1_FAST='1' if all(os.path.exists('%s/part16/k1kit_v7/fast5/%s.so' % (LIB, x)) for x in ('tmfast_core_v3', 'tmgen_core_v2')) else '0', CSC_OFF='1', PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
WIDE = (('wR', 'cen_wR'), ('wI', 'cen_wI'), ('w_le', 'cen_wle'), ('w_ok', 'cen_wok'))


def load(name, path, argv):
    old = sys.argv; sys.argv = argv
    try: s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    finally: sys.argv = old
    return m


def rows(name):
    with open('%s/%s' % (D, name), encoding='utf-8') as f:
        for l in f: yield l.rstrip('\n').split('\t')


def certificates(block, lift_file):
    key = '{"file": "%s"' % lift_file
    with lzma.open('%s/certificates/%s.jsonl.xz' % (D, block), 'rt', encoding='utf-8') as f:
        for l in f:
            if l.startswith(key): return json.loads(l)
    sys.exit('no certificates for ' + lift_file)


def run(args, env, what):
    r = subprocess.run([sys.executable, '-B'] + args, env=env, capture_output=True, text=True)
    if r.returncode: sys.exit('%s ended with a fault: %s' % (what, '\n'.join(r.stderr.strip().split('\n')[-3:])))


WRITER = {'a': ('write_lifts_a.py', {'VM_LEAFS': '25'}), 'b': ('write_lifts_b.py', {'VM_LEAFS': '60'}), 'c': ('write_lifts_a.py', {'VM_LEAFS': '25'}), 'd': ('write_lifts_a.py', {'VM_LEAFS': '25'})}
NAME = {'c': ('(vm_chunk_v7s.py = ', '(vm_chunk_v9s.py = '), 'd': ('(vm_chunk_v7s.py = ', '(vm_chunk_v8s.py = ')}            # editions c and d = edition a, with the name that the program had then in the head


def lift_text(n, g, d, T, edition):
    """steps 2 and 3: the text of the whole lift file SMKF<n>.<g>"""
    os.makedirs(T + '/o'); os.makedirs(T + '/q'); open(T + '/none.tsv', 'w').close()
    import gzip
    gzip.open(T + '/none.tsv.gz', 'wb').close()
    with open(T + '/records.jsonl', 'w') as f: f.writelines(json.dumps(r) + '\n' for r in d['records'])
    with open(T + '/lifts.jsonl', 'w') as f: f.writelines(json.dumps(r) + '\n' for r in d['lifts'])
    p, e = WRITER[edition]; run(['%s/%s' % (F, p), n, T + '/o', F + '/okform_gcall.tsv', T + '/none.tsv.gz', T + '/lifts.jsonl'], dict(ENV, VM_CENS=T + '/records.jsonl', **e), p)
    run([F + '/words_first.py', T + '/o', T + '/q', T + '/none.tsv'], ENV, 'words_first.py')
    t = open('%s/q/SMKF%s/G001.lean' % (T, n), encoding='utf-8').read()
    if len(os.listdir('%s/o/SMKC%s' % (T, n))) != 5: sys.exit('the lifts did not stay in one file')
    if g != 'G001': t = t.replace('SMKF%s.G001 (' % n, 'SMKF%s.%s (' % (n, g)).replace('ckp_SMKC%s_G001' % n, 'ckp_SMKC%s_%s' % (n, g))
    if edition in NAME: assert t.count(NAME[edition][0]) == 1; t = t.replace(*NAME[edition])
    return t


def cut(t, n, g, package, form, T, length):
    """step 4: {file name: text}"""
    old = 'SMKS' + n; os.makedirs('%s/f/SMKF%s' % (T, n))
    if form == '2':
        for a, b in WIDE: t = re.sub(r'\b%s\b' % a, b, t)
    with open('%s/f/SMKF%s/%s.lean' % (T, n, g), 'w', encoding='utf-8') as f: f.write(t)
    c = load('cut_long', F + '/cut_long.py', ['x', T + '/f', T + '/c', length])
    with contextlib.redirect_stdout(io.StringIO()): c.one('SMKF%s.%s' % (n, g))
    r = {}
    for f in sorted(os.listdir('%s/c/%s' % (T, old))):
        if f.endswith('.lean'): r['%s.%s' % (package, f[:-5])] = open('%s/c/%s/%s' % (T, old, f), encoding='utf-8').read().replace(old, package)
    return r


def texts(lift_file, words):
    """all files of one lift file: {module: text}; words = {module: edition of the last pass of words}"""
    q = next((r for r in rows('lifts.tsv') if r[0] == lift_file), None)
    if q is None: sys.exit('unknown lift file ' + lift_file)
    _, n, g, block, form, order, edition, length = q; W = load('words_second', F + '/words_second.py', ['x'])
    with tempfile.TemporaryDirectory(prefix='lift_') as T:
        t = lift_text(n, g, certificates(block, lift_file), T, edition)
        if form == '-': return {lift_file: W.words(t, words.get(lift_file, '0'))}
        if order != '0': t = W.words(t, order)
        r = cut(t, n, g, lift_file.split('.')[0], form, T, length)
    return {m: W.words(s, words.get(m, '0')) for m, s in r.items()}


def main():
    module, out = sys.argv[1:3]; every = len(sys.argv) > 3; me = next((r for r in rows('files.tsv') if r[0] == module), None)
    if me is None: sys.exit('no such file here: ' + module)
    mine = {r[0]: r for r in rows('files.tsv') if r[1] == me[1]}; r = texts(me[1], {m: x[2] for m, x in mine.items()}); bad = 0
    for m in sorted(mine) if every else [module]:
        if m not in r: print('NOT WRITTEN', m); bad = 1; continue
        s = r[m]; p = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True)
        q = '%s.%d.part' % (p, os.getpid())                          # written beside it and renamed: two calls for parts of one lift may run side by side
        with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(s)
        os.replace(q, p)
        if hashlib.sha256(s.encode()).hexdigest() != mine[m][3]: print('ANOTHER SUM', m); bad = 1
    sys.exit(bad)


if __name__ == '__main__': main()
