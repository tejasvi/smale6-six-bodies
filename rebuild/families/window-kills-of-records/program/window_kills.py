#!/usr/bin/env python3
"""window_kills.py MODULE OUT: writes the Lean files of one record of the family MUPOS1.EP (MODULE = MUPOS1.EP.<batch>.M<k>, with H, B<u> or L<p>
behind it where a record is spread over several files; all files of the record are written).

It takes the record out of data/records/<batch>.jsonl.zst, gives it to the program version of its batch with the settings below, and moves the
finished files to OUT. All numbers are integers or fractions, so the text is the same on every machine."""
import sys, os, re, json, runpy, shutil, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
BIN = {'MUPOS_SPLIT': 'bin', 'MUPOS_CACHE_CAP': '128'}
# batches -> program version, table of the cut program, settings (order of the enclosures, width of the t cells, depth in t, depth of the boxes, most evaluations), environment
WAYS = [(r'N01', 'ea_emit_v3', 'nomod', '3 8 2 1 300', {}),
        (r'N02', 'ea_emit_v4', 'nomod', '3 8 4 6 3000', dict(BIN, MUPOS_PACK='8')),
        (r'N(?:0[3-9]|1[0-8])', 'ea_emit_v5', 'nomod', '3 8 4 6 3000', dict(BIN, MUPOS_PACK='16')),
        (r'Q0[12]', 'ea_emit_v5', 'repos829', '3 8 4 6 3000', dict(BIN, MUPOS_PACK='16')),
        (r'N19|R6N', 'ea_emit_v5m', 'nomod', '3 8 4 6 3000', BIN),
        (r'Q1[ABC]', 'ea_emit_v5m', 'repos829', '3 8 4 6 3000', BIN),
        (r'W3C', 'ea_emit_w3', None, '3 8 4 8 3000', dict(BIN, MUPOS_CACHE_CAP='2', MUPOS_CORNER_LO='0'))]          # four of these records need seven halvings


def way(batch):
    return next(w for w in WAYS if re.fullmatch(w[0], batch))


def record(batch, k):
    p = subprocess.run(['zstd', '-dcq', os.path.join(DATA, 'records', batch + '.jsonl.zst')], stdout=subprocess.PIPE, check=True)
    for ln in p.stdout.decode().split('\n'):
        if ln.startswith('{"k":%d,' % k):
            return json.loads(ln)
    sys.exit('no record %d in batch %s' % (k, batch))


def write(batch, k, out):
    _, prog, table, args, env = way(batch)
    d = record(batch, k)
    os.environ.update(env)
    with tempfile.TemporaryDirectory() as t:
        rec = os.path.join(t, d['name'])                    # the record at its line of a file of its name: both stand in the head comment
        with open(rec, 'w') as fo:
            fo.write('\n' * d['line'] + json.dumps(d['r']) + '\n')
        with open(os.path.join(t, 'list'), 'w') as fo:      # a list of n rows, of which only row k is worked on
            for i in range(d['n']):
                fo.write('%s\t%d\t%d\n' % ((rec, d['line'], d['sigma']) if i == k else ('-', 0, 0)))
        a = [prog, os.path.join(t, 'list'), batch, os.path.join(t, 'src'), os.path.join(t, 'state')]
        if table:
            a += [os.path.join(DATA, 'prog_%s_c2.json' % table), 'MUPOS1.PT%sC2' % table, table + 'C2']
        else:
            a += [os.path.join(DATA, 'CutW_v4_k10.json')]
        os.makedirs(os.path.join(t, 'src'))
        sys.path.insert(0, HERE); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
        sys.argv = a + args.split() + ['%d/%d' % (k, d['n'])]
        runpy.run_path(os.path.join(HERE, prog + '.py'), run_name='__main__')
        n = 0
        for r, _, fs in os.walk(os.path.join(t, 'src')):
            for f in fs:
                q = os.path.join(out, os.path.relpath(r, os.path.join(t, 'src')), f); os.makedirs(os.path.dirname(q), exist_ok=True)
                shutil.move(os.path.join(r, f), q); n += 1
    return n


if __name__ == '__main__':
    m = re.fullmatch(r'MUPOS1\.EP\.(\w+)\.M(\d+)(?:H|[BL]\d+)?', sys.argv[1])
    if not m or not write(m[1], int(m[2]), sys.argv[2]):
        sys.exit('nothing written for ' + sys.argv[1])
