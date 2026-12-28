"""make_tree.py MODULE OUT: writes the Lean text of MODULE, and of the other files of the same tree or the same join, below the folder OUT.
A name H4BH1.<kind>.C<k>_<j>.M<i> or .Cell belongs to one tree: the program of its kind searches the tree, a second program prints it.
The other names are joins; they are printed from the list of cells alone. The environment variable NPROC gives the number of processes for a large tree."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
SEARCH = {'ANN': 'e4ann_v2', 'AR': 'e4ar_v1', 'AR4': 'e4ar4_v1', 'ZO': 'e4zo_v1', 'ZH': 'e4zh_v1', 'ZH2': 'e4zh_v2', 'ZL': 'e4zl_v1', 'ZB2': 'e4zb_v1', 'Z4M': 'e4prod_v14', 'E4L': 'e4prod_v11'}
PRINT = {'ANN': 'lean_emit_ann_v2', 'AR': 'lean_emit_ar_v1', 'AR4': 'lean_emit_ar4_v1', 'ZO': 'lean_emit_zo_v1', 'ZH': 'lean_emit_zh_v1', 'ZH2': 'lean_emit_zh2_v1', 'ZL': 'lean_emit_zl_v1', 'ZB2': 'lean_emit_zb_v1', 'Z4M': 'lean_emit_v9', 'E4L': 'lean_emit_v8'}
JOIN = {'ANNA': ('lean_emit_annasm_v2', ['5']), 'ARA': ('lean_emit_arasm_v1', ['15']), 'ARA4': ('lean_emit_ar4asm_v1', ['7']), 'ZOA': ('lean_emit_zoasm_v1', ['35'])}
BANDS = {'ZHA': ('lean_emit_zhasm_v1', 'bands-ZH.txt'), 'ZH2A': ('lean_emit_zh2asm_v1', 'bands-ZH2.txt'), 'ZLA': ('lean_emit_zlasm_v1', 'bands-ZL.txt')}
ZONE = {'ZONEFN': 'H4BH1.ZoneOrV1.zoneOr', 'ZONESOUND': 'H4BH1.ZoneOrSoundV1.zoneOr_sound', 'ZONEDEFMOD': 'H4BH1.ZoneOrV1', 'ZONESOUNDMOD': 'H4BH1.ZoneOrSoundV1'}
YF = {'YFFIRST': '1', 'MODMAXBITS': '2000', 'EXACTFRAC': '0.01'}
FORMS = {'main': ('e4prod_v11', 'lean_emit_v8', YF, False, '60', '30', '200'),                    # E4L: nearly all cells
         'first': ('e4prod_v8_rev1', 'lean_emit_v7', {'EXACTFRAC': '0.002'}, False, '60', '100', '150'),   # searched first: chunks of up to 100 boxes, slower search for one sort of certificate
         'second': ('e4prod_v9', 'lean_emit_v7', {'EXACTFRAC': '0.002'}, False, '60', '30', '120'),
         'deep': ('e4prod_v13', 'lean_emit_v8', YF, True, '90', '30', '200'),                         # one test more and deeper trees
         'corner': ('e4prod_v13', 'lean_emit_v8', dict(YF, CORNALL='1'), True, '90', '30', '200')}    # the same, with the corner test on every box
base = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'LANG': 'C.UTF-8', 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1', 'NPROC': os.environ.get('NPROC', '1')}
if os.environ.get('LD_PRELOAD'): base['LD_PRELOAD'] = os.environ['LD_PRELOAD']          # the cure of digits.sh reaches every program
def table(f):
    p = os.path.join(DATA, f)
    return [l.split() for l in open(p) if l.strip() and l[0] != '#'] if os.path.isfile(p) else []
def run(prog, args, env):
    r = subprocess.run([sys.executable, '-W', 'ignore', '-I', '-B', os.path.join(HERE, prog + '.py')] + args, env=env, capture_output=True, text=True)
    if r.returncode: sys.exit('%s ended with %d: %s' % (prog, r.returncode, (r.stdout + r.stderr)[-400:]))
    return r.stdout
def place(o, out):
    """every finished file gets its name in OUT in one step: several calls may write into one folder"""
    for b, _, fs in os.walk(o):
        for f in [x for x in fs if x.endswith('.lean')]:
            q = os.path.join(out, os.path.relpath(os.path.join(b, f), o)); os.makedirs(os.path.dirname(q), exist_ok=True); os.replace(os.path.join(b, f), q)
def tree(kind, k, j, out):
    env = dict(base, KILLS='real', CORNERZ='0', EXACTFRAC='0.01', BATCH='4096'); pre = dict(base, PREFIX='H4BH1.' + kind); mode, depth, leaves, chunks, prog, printer, v = 'cell', '90', '30', '200', SEARCH[kind], PRINT[kind], ['main']
    if kind == 'Z4M': env.update(Z4M='1', CORNALL='1', YFFIRST='1', MODMAXBITS='2000'); pre.update(ZONE, Z4M='1')
    elif kind == 'E4L':
        v = dict((t[0], t[1:]) for t in table('versions-E4L.txt')).get('C%d_%d' % (k, j), ['main']); prog, printer, more, zone, depth, leaves, chunks = FORMS[v[0]]; env.update(more); pre.update(ZONE if zone else {})
    else: env['CAPS'] = '1'
    par = {}
    if kind in ('ZH', 'ZH2', 'ZL'):
        f = [b for b in table('bands-%s.txt' % kind) if int(b[0]) <= k < int(b[1])][0]
        par = dict(zip(['ZPN', 'ZPD', 'ZRN', 'ZRD', 'ZH3'] if kind != 'ZL' else ['ZPN', 'ZPD', 'ZCN', 'ZCD', 'ZRN', 'ZRD', 'ZH3'], f[2:]))
    if kind == 'ZB2':
        f = [b for b in table('boxes-ZB2.txt') if int(b[0]) == k][0]; par = dict(zip(['ZKTN', 'ZKTD', 'ZRN', 'ZRD', 'ZCN', 'ZCD', 'ZHN', 'ZHD'], f[3:11])); env['ROOTBOX'] = f[11]; mode = 'lit'
    env.update(par); pre.update(par)
    with tempfile.TemporaryDirectory(dir=out) as t:
        p = os.path.join(t, 'tree.pkl'); s = run(prog, [str(k), str(j), p, depth, leaves, '1'], env)
        if ' unres 0 ' not in s: sys.exit('the tree is not complete: ' + s[-300:])
        o = os.path.join(t, 'o'); run(printer, [p, o, chunks, mode], pre)
        d = os.path.join(o, 'H4BH1', kind, 'C%d_%d' % (k, j)); a = 'set_option Elab.async false\n'
        for f in sorted(os.listdir(d)) if len(v) > 1 else []:          # files of a very large tree or of a searched-first cell that got one line more
            if f[:-5] in v[1:] or ('M' in v[1:] and f[0] == 'M'):
                q = os.path.join(d, f); s = open(q, encoding='utf-8').read(); open(q, 'w', encoding='utf-8').write(s.replace(a, a + 'set_option maxHeartbeats 0\n', 1))
        place(o, out)
def main():
    mod, out = sys.argv[1], os.path.abspath(sys.argv[2]); os.makedirs(out, exist_ok=True); m = re.fullmatch(r'H4BH1\.([A-Z0-9a-z]+)\.C(\d+)_(\d+)\.(M\d+|Cell)', mod)
    if m and m.group(1) in SEARCH: tree(m.group(1), int(m.group(2)), int(m.group(3)), out)
    else:
        m = re.fullmatch(r'H4BH1\.([A-Z0-9a-z]+)\.(?:B(\d+)_(\d+)\.)?(K\d+|Final|Col\d+)', mod)
        if not m: sys.exit('no program for ' + mod)
        kind = m.group(1)
        with tempfile.TemporaryDirectory(dir=out) as t:
            ok = os.path.join(t, 'cells.txt'); o = os.path.join(t, 'o'); os.makedirs(o)
            if kind in JOIN: run(JOIN[kind][0], [o] + JOIN[kind][1] + [ok], base)
            elif kind in BANDS: b = [b for b in table(BANDS[kind][1]) if b[0] == m.group(2) and b[1] == m.group(3)][0]; run(BANDS[kind][0], [o] + b + [ok], base)
            elif kind in ('E4L', 'Z4M'): run('lean_emit_cols_v3' if kind == 'E4L' else 'lean_emit_cols_z1', [o, 'H4BH1.' + kind], base)
            else: sys.exit('no program for ' + mod)
            place(o, out)
    if not os.path.isfile(os.path.join(out, mod.replace('.', '/') + '.lean')): sys.exit('the programs ran, but did not write ' + mod)
if __name__ == '__main__': main()
