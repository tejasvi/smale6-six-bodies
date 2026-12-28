#!/usr/bin/env python3
"""emit_piece.py KIT.json PIECE.jsonl TAG OUTDIR SCRATCH MANIFEST [PER]: the Lean modules RCF1<TAG>K<kk> of one piece, PER (8) leaves a module set, ten modules a set.
Environment: EMIT_ONLY = the numbers of the sets that are wanted; EMIT_R2_MIN = a radius that records of the second kit are raised to."""
import sys, os, json, re, subprocess
kitf, colf, coltag, outdir, sroot, manf = sys.argv[1:7]
per = int(sys.argv[7]) if len(sys.argv) > 7 else 8
r2min = int(os.environ['EMIT_R2_MIN']) if os.environ.get('EMIT_R2_MIN') else 0
assert re.fullmatch(r'[A-Za-z0-9]+', coltag), coltag
MULTI = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'merge_leaves.py')
oks = []
for ln, l in enumerate(open(colf), 1):
    r = json.loads(l)
    if r.get('status') == 'ok' and 'P' in r:
        oks.append((ln, r))
names = set()
with open(manf, 'x') as fm:
    only = set(int(x) for x in os.environ['EMIT_ONLY'].split(',')) if os.environ.get('EMIT_ONLY') else None
    for k in range(0, len(oks), per):
        if only is not None and (k // per) not in only:
            continue
        chunk = oks[k:k + per]
        mod = 'RCF1%sK%02d' % (coltag, k // per)
        mods = [mod + x for x in ('D', 'E', 'Y', 'S', 'PL', 'PR', 'PB', 'PT', 'C', '')]
        for m in mods:
            assert m not in names, ('duplicate module name', m)
            assert not os.path.exists(os.path.join(outdir, m + '.lean')), ('module exists', m)
            names.add(m)
        scr = os.path.join(sroot, mod)
        os.makedirs(scr, exist_ok=False)
        need_raise = r2min > 0 and any(int(r.get('R2', 0)) < r2min for _, r in chunk)
        if need_raise:
            rfile = os.path.join(sroot, mod + '_raised.jsonl')
            emitted_r2 = []
            with open(rfile, 'x') as fr:
                for _, r in chunk:
                    assert r.get('form') == 'LBCQSWX1', ('EMIT_R2_MIN only allowed on LBCQSWX1', r.get('form'))
                    rc = dict(r)
                    r2_new = max(int(rc['R2']), r2min)
                    rc['R2'] = r2_new
                    if isinstance(rc.get('checks'), dict) and 'R2' in rc['checks']:
                        rc['checks'] = dict(rc['checks'], R2=r2_new)
                    emitted_r2.append(r2_new)
                    fr.write(json.dumps(rc) + '\n')
            src_arg = rfile
            lines_arg = ','.join(str(i + 1) for i in range(len(chunk)))
        else:
            src_arg = colf
            lines_arg = ','.join(str(ln) for ln, _ in chunk)
            emitted_r2 = [int(r.get('R2', 0)) for _, r in chunk]
        p = subprocess.run([sys.executable, '-I', '-B', MULTI, kitf, src_arg, lines_arg, mod, outdir, scr], capture_output=True, text=True)
        if p.returncode != 0:
            fm.write(json.dumps(dict(mod=mod, status='emit_fail', lines=[ln for ln, _ in chunk], err=(p.stderr or p.stdout)[-600:])) + '\n'); fm.flush()
            continue
        info = json.loads(p.stdout.strip().splitlines()[-1])
        fm.write(json.dumps(dict(mod=mod, status='emitted', col=os.path.basename(colf), lines=[ln for ln, _ in chunk],
                                 r2=emitted_r2, boxes=[dict(pc=r['box']['pc'], hw=r['box']['hw']) for _, r in chunk],
                                 cls=[r.get('cls') for _, r in chunk], types=[r.get('type') for _, r in chunk],
                                 dint=[r.get('dint') for _, r in chunk], pieces=info.get('pieces'), modules=info.get('modules'))) + '\n')
        fm.flush()
print(json.dumps(dict(col=os.path.basename(colf), ok_records=len(oks), chunks=(len(oks) + per - 1) // per, modules=len(names), r2min=r2min)))
