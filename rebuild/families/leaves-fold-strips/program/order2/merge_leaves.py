#!/usr/bin/env python3
"""merge_leaves.py KIT.json RECORDS.jsonl LINES MOD OUTDIR SCRATCH: writes the ten modules of every leaf in LINES with one_leaf.py and joins them part by part, each leaf in its own namespace MOD.L<i>."""
import sys, os, json, re, subprocess
EM = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'one_leaf.py')
PY = sys.executable
kitf, recs, lines, mod, outdir, scratch = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3].split(',')], sys.argv[4], sys.argv[5], sys.argv[6]
PARTS = ['D', 'E', 'Y', 'S', 'PL', 'PR', 'PB', 'PT', 'C', '']
os.makedirs(scratch, exist_ok=True)
assert not os.listdir(scratch), 'SCRATCH must be empty'
leaves = []
for i, ln in enumerate(lines):
    tm = '%sZ%d' % (mod, i)
    p = subprocess.run([PY, '-I', '-B', EM, kitf, recs, str(ln), tm, scratch], capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit('single emitter failed on line %d: %s' % (ln, (p.stderr or p.stdout)[-800:]))
    info = json.loads(p.stdout.strip().splitlines()[-1])
    leaves.append((i, ln, tm, info))
merged = {}
for X in PARTS:
    imports = []; bodies = []
    for (i, ln, tm, info) in leaves:
        txt = open(os.path.join(scratch, tm + X + '.lean')).read()
        head, sep, rest = txt.partition('\nnamespace %s\n' % tm)
        assert sep, ('no namespace line', tm, X)
        for l in head.splitlines():
            if l.startswith('import '):
                m = l[len('import '):].strip()
                mm = re.fullmatch(re.escape(tm) + r'(D|E|Y|S|PL|PR|PB|PT|C)', m)
                if mm: m = mod + mm.group(1)
                if m not in imports: imports.append(m)
        body, sep2, tail = rest.rpartition('\nend %s\n' % tm)
        assert sep2, ('no end line', tm, X)
        ns = '%s.L%d' % (mod, i)
        bl = ['', '/-! leaf %d = record line %d of %s -/' % (i, ln, os.path.basename(recs)), 'namespace %s' % ns, body, 'end %s' % ns]
        for t in tail.splitlines():
            if t.startswith('#print axioms %s.' % tm):
                bl.append(t.replace('#print axioms %s.' % tm, '#print axioms %s.' % ns))
        bodies.append('\n'.join(bl))
    hdr = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
    doc = '/-! # %s%s (rcinfFold1 multi-leaf merge of c127cornU hc2_swapx_emit_v1 leaf modules; %d leaves, record lines %s of %s) -/' % (
        mod, X, len(leaves), ','.join(str(l) for _, l, _, _ in leaves), os.path.basename(recs))
    merged[mod + X] = '\n'.join(['import %s' % m for m in imports] + [''] + hdr + [doc] + bodies + [''])
for m in merged:
    if os.path.exists(os.path.join(outdir, m + '.lean')): sys.exit('refusing existing ' + m)
for m, t in merged.items():
    with open(os.path.join(outdir, m + '.lean'), 'x') as fo: fo.write(t)
print(json.dumps(dict(mod=mod, leaves=len(leaves), lines=[l for _, l, _, _ in leaves], modules=[mod + X for X in PARTS],
                      pieces=[info.get('pieces') for _, _, _, info in leaves])))
