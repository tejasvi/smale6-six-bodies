import os, re, sys, json, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gbip_shard_v2', os.path.join(HERE, 'gbip_shard_v2.py'))
S2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S2)
PIECE_RE = re.compile('^  (pieceClosedQ?)_(\\w+) ROOT (\\d+) (\\d+) (0x[0-9a-f]+) \\(by decide \\+kernel\\)$')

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
    i = 0
    root_line = None
    top_stmt = None
    while i < len(lines):
        l = lines[i]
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
        i += 1
    assert root_line and top_stmt and pieces, S
    Q = PC == 'pieceClosedQ'
    BP = 'BoxClosedPQ_' if Q else 'BoxClosedP_'
    GL = 'glueQP' if Q else 'glueP'
    TOP = 'boxClosedQ_of_P0_' if Q else 'boxClosed_of_P0_'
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
            if a in pieces and b in pieces and (pieces[a][0] + pieces[b][0] <= LP) and (a not in kids) and (b not in kids):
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
                out.append(f'kpiece p{k[0]} : {BP}{LC} ROOT {d} {p} :=')
                out.append(f'  {PC}_{LC} ROOT {d} {p} {hex(v)}')
            else:
                out.append(f'theorem p{k[0]} : {BP}{LC} ROOT {d} {p} :=')
                out.append(f'  {PC}_{LC} ROOT {d} {p} {hex(v)} (by decide +kernel)')
            out.append('')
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
    return (out, {'group': S, 'pieces_in': n0, 'pieces_out': k[0], 'leaves': L0, 'max_piece': max((v[0] for v in pieces.values()))})
