import os, re, sys, time, json, hashlib, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
S2 = _load('gbip_shard_v2', 'gbip_shard_v2.py')
BF = None

def builders():
    global BF
    if BF is None:
        BF = _load('gbip_builder_v2', 'gbip_builder_v2.py')
    return BF
PL = _load('gbip_plan_v2', 'gbip_plan_v2.py')
LEAN_CHART = S2.LEAN_CHART
NS = 'Smale6AllMasses.CaseIpB2.SliceProdV1'
FAM = {'P': {'import': 'CaseIpB2SlicePathV4', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkV5', 'Smale6AllMasses.CaseIpB2.SlicePathV4'], 'BP': 'BoxClosedP_', 'PC': 'pieceClosed_', 'GL': 'glueP', 'TOP': 'boxClosed_of_P0_', 'BC': 'BoxClosed_', 'mod': 'GbSl_', 'thm': 'S_'}, 'Q': {'import': 'CaseIpB2SlicePathQV1', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkQV2', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathQV1'], 'BP': 'BoxClosedPQ_', 'PC': 'pieceClosedQ_', 'GL': 'glueQP', 'TOP': 'boxClosedQ_of_P0_', 'BC': 'BoxClosedQ_', 'mod': 'GbSlQ_', 'thm': 'SQ_'}, 'P6': {'import': 'CaseIpB2SlicePathV6', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV6', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV6'], 'BP': 'BoxClosedP6_', 'PC': 'pieceClosed6_', 'GL': 'glue6P', 'TOP': 'boxClosed6_of_P0_', 'BC': 'BoxClosedV6_', 'mod': 'GbSl6_', 'thm': 'S6_'}, 'P13': {'import': 'CaseIpB2SlicePathV13', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV13', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV13'], 'BP': 'BoxClosedP13_', 'PC': 'pieceClosed13_', 'GL': 'glue13P', 'TOP': 'boxClosed13_of_P0_', 'BC': 'BoxClosedV13_', 'mod': 'GbSl13_', 'thm': 'S13_'}, 'P11': {'import': 'CaseIpB2SlicePathV11', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV11', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV11'], 'BP': 'BoxClosedP11_', 'PC': 'pieceClosed11_', 'GL': 'glue11P', 'TOP': 'boxClosed11_of_P0_', 'BC': 'BoxClosedV11_', 'mod': 'GbSl11_', 'thm': 'S11_'}, 'P10': {'import': 'CaseIpB2SlicePathV10', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV10', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV10'], 'BP': 'BoxClosedP10_', 'PC': 'pieceClosed10_', 'GL': 'glue10P', 'TOP': 'boxClosed10_of_P0_', 'BC': 'BoxClosedV10_', 'mod': 'GbSl10_', 'thm': 'S10_'}, 'P9': {'import': 'CaseIpB2SlicePathV9', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV9', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV9'], 'BP': 'BoxClosedP9_', 'PC': 'pieceClosed9_', 'GL': 'glue9P', 'TOP': 'boxClosed9_of_P0_', 'BC': 'BoxClosedV9_', 'mod': 'GbSl9_', 'thm': 'S9_'}, 'P8': {'import': 'CaseIpB2SlicePathV8', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV8', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV8'], 'BP': 'BoxClosedP8_', 'PC': 'pieceClosed8_', 'GL': 'glue8P', 'TOP': 'boxClosed8_of_P0_', 'BC': 'BoxClosedV8_', 'mod': 'GbSl8_', 'thm': 'S8_'}, 'P7': {'import': 'CaseIpB2SlicePathV7', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkPV7', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathV7'], 'BP': 'BoxClosedP7_', 'PC': 'pieceClosed7_', 'GL': 'glue7P', 'TOP': 'boxClosed7_of_P0_', 'BC': 'BoxClosedV7_', 'mod': 'GbSl7_', 'thm': 'S7_'}, 'Q3': {'import': 'CaseIpB2SlicePathQ3V1', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkQV3', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathQ3V1'], 'BP': 'BoxClosedPQ3_', 'PC': 'pieceClosedQ3_', 'GL': 'glueQ3P', 'TOP': 'boxClosedQ3_of_P0_', 'BC': 'BoxClosedQ3_', 'mod': 'GbSlQ3_', 'thm': 'SQ3_'}, 'Q4': {'import': 'CaseIpB2SlicePathQ4V1', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkQV4', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathQ4V1'], 'BP': 'BoxClosedPQ4_', 'PC': 'pieceClosedQ4_', 'GL': 'glueQ4P', 'TOP': 'boxClosedQ4_of_P0_', 'BC': 'BoxClosedQ4_', 'mod': 'GbSlQ4_', 'thm': 'SQ4_'}, 'Q6': {'import': 'CaseIpB2SlicePathQ6V1', 'opens': ['Smale6AllMasses.CaseIpB2.SliceCkQV6', 'Smale6AllMasses.CaseIpB2.SlicePathV4', 'Smale6AllMasses.CaseIpB2.SlicePathQ6V1'], 'BP': 'BoxClosedPQ6_', 'PC': 'pieceClosedQ6_', 'GL': 'glueQ6P', 'TOP': 'boxClosedQ6_of_P0_', 'BC': 'BoxClosedQ6_', 'mod': 'GbSlQ6_', 'thm': 'SQ6_'}}
BF3 = None

def builders3():
    global BF3
    if BF3 is None:
        BF3 = _load('gbip_builder_v4', 'gbip_builder_v4.py')
    return BF3
BF13 = None

def builders13():
    global BF13
    if BF13 is None:
        BF13 = _load('gbip_builder_v14', 'gbip_builder_v14.py')
    return BF13
BF11 = None

def builders11():
    global BF11
    if BF11 is None:
        BF11 = _load('gbip_builder_v12', 'gbip_builder_v12.py')
    return BF11
BF9 = None

def builders9():
    global BF9
    if BF9 is None:
        BF9 = _load('gbip_builder_v9', 'gbip_builder_v9.py')
    return BF9
BF8 = None

def builders8():
    global BF8
    if BF8 is None:
        BF8 = _load('gbip_builder_v8', 'gbip_builder_v8.py')
    return BF8
BF7 = None

def builders7():
    global BF7
    if BF7 is None:
        BF7 = _load('gbip_builder_v7', 'gbip_builder_v7.py')
    return BF7
BF6 = None

def builders6():
    global BF6
    if BF6 is None:
        BF6 = _load('gbip_builder_v6', 'gbip_builder_v6.py')
    return BF6
BF5 = None

def builders5():
    global BF5
    if BF5 is None:
        BF5 = _load('gbip_builder_v5', 'gbip_builder_v5.py')
    return BF5

def split_chart(cf):
    if ':' in cf:
        f, c = cf.split(':', 1)
        return (f, c)
    return ('P', cf)

def lint(x):
    return f'({x})' if x < 0 else f'{x}'

def norm_kills(t):
    tag = t[0]
    if tag == 'split':
        return ('split', t[1], norm_kills(t[2]), norm_kills(t[3]))
    if tag == 'geomB':
        return ('geomB', norm_kills(t[1]))
    if tag == 'stepQ':
        return ('stepQ', t[1], norm_kills(t[2]))
    if tag == 'branch3':
        return ('branch3', t[1], norm_kills(t[2]), norm_kills(t[3]), norm_kills(t[4]))
    if tag == 'leafAll3':
        return ('leafAll3', t[1]) + tuple(('lu' if k == 'degQ' else k for k in t[2:5]))
    if tag == 'leafBr':
        return ('leafBr', t[1], 'lu' if t[2] == 'degQ' else t[2])
    return t

def emit_module(fam, chart, sid, box, g):
    F = FAM[fam]
    X = LEAN_CHART[chart]
    mod = f"{F['mod']}{X}_{sid}"
    S = f"{F['thm']}{X}_{sid}"
    L = [f"/- {mod} (gbip_shard_v3; chart {fam}:{chart}; shard {sid}; box {box}). Generated: Nat trees (v2 format) + {F['import']}. -/", '', f"import {F['import']}", '', 'set_option Elab.async false', '', f'namespace {NS}', '']
    L += [f'open {o}' for o in F['opens']] + ['', f'namespace {S}', '', f"noncomputable def ROOT : Box8 := Box8.mk {' '.join((lint(x) for x in box))}", '']
    stats = {'pieces': [], 'bits': 0}
    ctr = [0]

    def rec(n):
        if n[0] == 'piece':
            _, d, p, tr = n
            ctr[0] += 1
            k = ctr[0]
            v, nb = S2.encode(tr)
            stats['pieces'].append(S2.nleaves(tr))
            stats['bits'] += nb
            L.append(f"theorem p{k} : {F['BP']}{X} ROOT {d} {p} :=")
            L.append(f"  {F['PC']}{X} ROOT {d} {p} {hex(v)} (by decide +kernel)")
            L.append('')
            return f'p{k}'
        _, ax, d, p, a, b = n
        return f"({F['GL']}{ax}_{X} ROOT {d} {p} {rec(a)} {rec(b)})"
    gl = rec(g)
    qual = re.sub('\\bROOT\\b', f'{S}.ROOT', gl)
    qual = re.sub('\\b(p\\d+)\\b', lambda m: f'{S}.{m.group(1)}', qual)
    L += [f'end {S}', '', f"theorem {S} : {F['BC']}{X} {' '.join((lint(x) for x in box))} :=", f"  {F['TOP']}{X} {S}.ROOT {qual}", '', f'#print axioms {S}', '', f'end {NS}', '']
    return (mod, S, '\n'.join(L), stats)

def build_and_emit(chart_field, sid, box, outdir, npiece=40, maxd=30, max_leaves=10 ** 7, pick='base', max_fails=2048):
    if '@' in chart_field:
        chart_field, pick = chart_field.split('@', 1)
    fam, chart = split_chart(chart_field)
    if fam in ('P', 'P6', 'P7', 'P8', 'P9', 'P10', 'P11') and BF13 is not None:
        raise RuntimeError(fam + ' shard in a process that already built P13 shards: refuse (one rw1 family per process)')
    if fam in ('P', 'P6', 'P7', 'P8', 'P9', 'P10', 'P13') and BF11 is not None:
        raise RuntimeError(fam + ' shard in a process that already built P11 shards: refuse (one rw1 family per process)')
    if fam == 'P13':
        if BF3 is not None or BF5 is not None or BF7 is not None or (BF8 is not None) or (BF9 is not None):
            raise RuntimeError('P13 shard in a process that already built P6..P10 shards: refuse (one rw1 family per process)')
        B = builders13()
        root = PL.root_of('P', chart)
        if pick.endswith('+fr'):
            pick = pick[:-3]
            cls = B.BuilderP13FR
        else:
            cls = B.BuilderP13F
    elif fam == 'P11':
        if BF3 is not None or BF5 is not None or BF7 is not None or (BF8 is not None) or (BF9 is not None):
            raise RuntimeError('P11 shard in a process that already built P6..P10 shards: refuse (one rw1 family per process)')
        B = builders11()
        root = PL.root_of('P', chart)
        if pick.endswith('+fr'):
            pick = pick[:-3]
            cls = B.BuilderP11FR
        else:
            cls = B.BuilderP11F
    elif fam == 'P10':
        if BF3 is not None and BF3.B3._P_PATCHED[0] or (BF5 is not None and BF5._P7_PATCHED[0]) or (BF7 is not None and BF7._P8_PATCHED[0]) or (BF8 is not None):
            raise RuntimeError('P10 shard in a process that already built P6 / P7 / P8 / P9 shards: refuse (one rw1 family per process)')
        B = builders9()
        root = PL.root_of('P', chart)
        cls = B.BuilderP10F
    elif fam == 'P9':
        if BF3 is not None and BF3.B3._P_PATCHED[0] or (BF5 is not None and BF5._P7_PATCHED[0]) or (BF7 is not None and BF7._P8_PATCHED[0]):
            raise RuntimeError('P9 shard in a process that already built P6 / P7 / P8 shards: refuse (one rw1 family per process)')
        B = builders8()
        root = PL.root_of('P', chart)
        cls = B.BuilderP9F
    elif fam == 'P8':
        if BF3 is not None and BF3.B3._P_PATCHED[0] or (BF5 is not None and BF5._P7_PATCHED[0]):
            raise RuntimeError('P8 shard in a process that already built P6 / P7 shards: refuse (one rw1 family per process)')
        B = builders7()
        root = PL.root_of('P', chart)
        cls = B.BuilderP8F
    elif fam == 'Q6':
        B = builders6()
        root = PL.root_of('Q', chart)
        cls = B.BuilderQ6F
    elif fam == 'P7':
        if BF7 is not None and BF7._P8_PATCHED[0]:
            raise RuntimeError('P7 shard in a process that already built P8 shards: refuse (one rw1 family per process)')
        if BF3 is not None and BF3.B3._P_PATCHED[0]:
            raise RuntimeError('P7 shard in a process that already built P6 shards: refuse (one rw1 family per process)')
        B = builders5()
        root = PL.root_of('P', chart)
        cls = B.BuilderP7F
    elif fam in ('P6', 'Q3', 'Q4'):
        if fam == 'P6' and BF5 is not None and BF5._P7_PATCHED[0]:
            raise RuntimeError('P6 shard in a process that already built P7 shards: refuse (one rw1 family per process)')
        B = builders3()
        root = PL.root_of('P' if fam == 'P6' else 'Q', chart)
        cls = {'P6': B.BuilderP6F, 'Q3': B.BuilderQ3F, 'Q4': B.BuilderQ4F}[fam]
    else:
        B = builders()
        if fam == 'P' and (BF3 is not None and BF3.B3._P_PATCHED[0] or (BF5 is not None and BF5._P7_PATCHED[0])):
            raise RuntimeError('v5 chart P shard in a process whose cover_v4.kill_try carries the rw1 fallback: refuse (would emit rw1 leaves)')
        root = PL.root_of(fam, chart)
        cls = B.BuilderPF if fam == 'P' else B.BuilderQF
    Bd = cls(chart, root, pick=pick, maxd=maxd, npiece=npiece, max_leaves=max_leaves, max_fails=max_fails)
    c0 = os.times()
    t0 = time.time()
    t = Bd.build(box)
    dt = time.time() - t0
    c1 = os.times()
    rec = {'family': fam, 'chart': chart, 'sid': sid, 'box': box, 'npiece': npiece, 'maxd': maxd, 'pick': pick, 'py_s': round(dt, 2), 'py_cpu_s': round(c1.user - c0.user + (c1.system - c0.system), 2), 'nleaf_builder': Bd.nleaf, 'kstat': Bd.kstat, 'fails': Bd.fails[:64], 'nfails': len(Bd.fails)}
    if t is None:
        rec['status'] = 'BUILD_FAIL'
        rec['why'] = 'budget' if not Bd.fails else 'maxdepth+budget'
        return rec
    if fam in ('Q', 'Q3', 'Q4', 'Q6'):
        t = norm_kills(t)
    os.makedirs(outdir, exist_ok=True)

    def emit_one(sub_sid, sub_box, tree):
        g = S2.cut(tree, npiece)
        mod, S, txt, st = emit_module(fam, chart, sub_sid, sub_box, g)
        fn = os.path.join(outdir, mod + '.lean')
        with open(fn + '.part', 'w') as f:
            f.write(txt)
        os.replace(fn + '.part', fn)
        acc = {}
        S2.kills(tree, acc)
        return {'sid': sub_sid, 'box': sub_box, 'module': mod, 'theorem': S, 'lean': fn, 'lean_sha256': hashlib.sha256(txt.encode()).hexdigest(), 'pieces': len(st['pieces']), 'piece_leaves': st['pieces'], 'tree_bits': st['bits'], 'kills': acc}
    if not (Bd.fails or B.has_fail(t)):
        m = emit_one(sid, box, t)
        rec.update(m)
        rec.update({'status': 'EMITTED', 'subs': [m], 'emit_s': round(time.time() - t0, 2)})
        return rec
    subs = []
    holes = []

    def walk(tr, b, digits):
        if tr[0] == 'FAIL':
            holes.append({'rel': ''.join(map(str, digits)), 'box': b})
            return
        if not B.has_fail(tr):
            subs.append(emit_one(sid + ''.join(map(str, digits)), b, tr))
            return
        assert tr[0] == 'split', tr[0]
        ax = tr[1]
        mid = (b[2 * ax] + b[2 * ax + 1]) // 2
        bl = list(b)
        br = list(b)
        bl[2 * ax + 1] = mid
        br[2 * ax] = mid
        walk(tr[2], bl, digits + [2 * ax])
        walk(tr[3], br, digits + [2 * ax + 1])
    walk(t, list(box), [])
    rec.update({'status': 'DEG', 'subs': subs, 'holes': holes, 'nholes': len(holes), 'emit_s': round(time.time() - t0, 2)})
    return rec
