import os, re, sys, json, glob, hashlib, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gbip_shard_v2', os.path.join(HERE, 'gbip_shard_v2.py'))
S2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S2)
LCS = 'CplxPos|RPosHi|RNegInf|RNegMid|RNegHi|RPosLo'
PIECE_RE = re.compile('^  (pieceClosed[A-Z0-9]*)_(' + LCS + ') ROOT (\\d+) (\\d+) (0x[0-9a-f]+) \\(by decide \\+kernel\\)$')
FAMTAB = {'pieceClosed': ('BoxClosedP_', 'glueP', 'boxClosed_of_P0_'), 'pieceClosedQ': ('BoxClosedPQ_', 'glueQP', 'boxClosedQ_of_P0_'), 'pieceClosed6': ('BoxClosedP6_', 'glue6P', 'boxClosed6_of_P0_'), 'pieceClosed7': ('BoxClosedP7_', 'glue7P', 'boxClosed7_of_P0_'), 'pieceClosed8': ('BoxClosedP8_', 'glue8P', 'boxClosed8_of_P0_'), 'pieceClosedQ3': ('BoxClosedPQ3_', 'glueQ3P', 'boxClosedQ3_of_P0_'), 'pieceClosedQ4': ('BoxClosedPQ4_', 'glueQ4P', 'boxClosedQ4_of_P0_'), 'pieceClosedQ6': ('BoxClosedPQ6_', 'glueQ6P', 'boxClosedQ6_of_P0_'), 'pieceClosed9': ('BoxClosedP9_', 'glue9P', 'boxClosed9_of_P0_'), 'pieceClosed10': ('BoxClosedP10_', 'glue10P', 'boxClosed10_of_P0_'), 'pieceClosed11': ('BoxClosedP11_', 'glue11P', 'boxClosed11_of_P0_'), 'pieceClosed13': ('BoxClosedP13_', 'glue13P', 'boxClosed13_of_P0_')}
LEAN_CHART = {'Cplx_pos': 'CplxPos', 'R_pos_hi': 'RPosHi', 'R_neg_inf': 'RNegInf', 'R_neg_mid': 'RNegMid', 'R_neg_hi': 'RNegHi', 'R_pos_lo': 'RPosLo'}

def digits_of(d, p):
    ds = []
    for _ in range(d):
        ds.append(p % 8)
        p //= 8
    return tuple(ds[::-1])

def code_p(ds):
    p = 0
    for x in ds:
        p = 8 * p + x
    return p

def recut_body(lines, LP, mode):
    S = lines[0].split()[1]
    pieces = {}
    PC = LC = None
    root_line = top_stmt = None
    for l in lines:
        if l.startswith('noncomputable def ROOT'):
            root_line = l
        m = PIECE_RE.match(l)
        if m:
            PC, LC = (m.group(1), m.group(2))
            d, p, N = (int(m.group(3)), int(m.group(4)), int(m.group(5), 16))
            t = S2.decode(N)
            pieces[digits_of(d, p)] = (S2.nleaves(t), t)
        if l.startswith(f'theorem {S} :'):
            top_stmt = l
    assert root_line and top_stmt and pieces and (PC in FAMTAB), (S, PC)
    BP, GL, TOP = FAMTAB[PC]
    n0 = len(pieces)
    L0 = sum((v[0] for v in pieces.values()))
    changed = True
    while changed:
        changed = False
        kids = {}
        for q in pieces:
            for j in range(len(q)):
                kids.setdefault(q[:j], set()).add(q[j])
        for q in sorted(kids, key=len, reverse=True):
            ks = sorted(kids[q])
            if len(ks) != 2:
                continue
            a, b = (q + (ks[0],), q + (ks[1],))
            if a in pieces and b in pieces and (pieces[a][0] + pieces[b][0] <= LP):
                ax = ks[0] // 2
                assert ks == [2 * ax, 2 * ax + 1]
                t = ('split', ax, pieces[a][1], pieces[b][1])
                del pieces[a]
                del pieces[b]
                pieces[q] = (S2.nleaves(t), t)
                changed = True
    assert sum((v[0] for v in pieces.values())) == L0
    kids = {}
    for q in pieces:
        for j in range(len(q)):
            kids.setdefault(q[:j], set()).add(q[j])
    out = [f'namespace {S}', '', root_line, '']
    names = {}
    k = [0]

    def emit(n):
        if n in pieces:
            k[0] += 1
            d = len(n)
            p = code_p(n)
            v, _ = S2.encode(pieces[n][1])
            assert S2.norm(S2.decode(v)) == S2.norm(pieces[n][1]), ('roundtrip', S, n)
            if mode == 'kp':
                out.extend([f'kpiece p{k[0]} : {BP}{LC} ROOT {d} {p} :=', f'  {PC}_{LC} ROOT {d} {p} {hex(v)}', ''])
            else:
                out.extend([f'theorem p{k[0]} : {BP}{LC} ROOT {d} {p} :=', f'  {PC}_{LC} ROOT {d} {p} {hex(v)} (by decide +kernel)', ''])
            names[n] = f'p{k[0]}'
            return
        for x in sorted(kids[n]):
            emit(n + (x,))
    emit(())

    def glue(n):
        if n in pieces:
            return f'{S}.{names[n]}'
        ks = sorted(kids[n])
        ax = ks[0] // 2
        return f'({GL}{ax}_{LC} {S}.ROOT {len(n)} {code_p(n)} {glue(n + (ks[0],))} {glue(n + (ks[1],))})'
    out += [f'end {S}', '', top_stmt, f'  {TOP}{LC} {S}.ROOT {glue(())}', '', f'#print axioms {S}']
    return (out, n0, k[0], L0)

def body_and_head(fn, thm, sha):
    txt = open(fn).read()
    if sha:
        assert hashlib.sha256(txt.encode()).hexdigest() == sha, ('sha mismatch', fn)
    L = txt.split('\n')
    i0 = L.index(f'namespace {thm}')
    i1 = L.index(f'#print axioms {thm}')
    head = [x for x in L[:i0] if x.startswith(('import ', 'open ', 'set_option ', 'namespace '))]
    return (head, L[i0:i1 + 1])
