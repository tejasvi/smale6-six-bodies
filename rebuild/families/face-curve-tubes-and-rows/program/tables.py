#!/usr/bin/env python3
"""tables.py: the packed tables of Lean files that hold Taylor models, and the way back to the texts.
  one   DATA CODEC HEADS OUT MODULE [core]      one text (and nothing else) -> OUT/<path>.lean, held against its SHA-256
  all   DATA CODEC HEADS OUT LANES [PATTERN]    every text whose name fits the regular expression
  check DATA CODEC HEADS LANES [PATTERN] [EVERY] every (EVERY = 10: each tenth) text is made in memory and held against its SHA-256; nothing is written
  sums  DATA CODEC HEADS LANES FILE              the same for every text; FILE gets one line a text: module TAB SHA-256 of the text as it was made now
  core  DATA CODEC HEADS LANES [PATTERN] [EVERY] check without the second file: does the inequality of the check hold with the new numbers in every tube?
  names DATA LANES                              every module of the tables with its SHA-256
  pack  RECORDS.. DATA BLOCK LANES              records of the codec -> DATA (how the tables were made)
DATA: index.tsv.xz (one line a block: its first module, numbers of the two files that hold its parts, number of modules); core-NN.zip (skeletons, centre series); second-NN.zip (what the inverse series lacks after its prediction); one stored member a block, named by the line of the index.
CODEC: program/codec.cpp, compiled.   HEADS: data/heads.txt.xz, unpacked.   Only the Python standard library is used.
With 'core' the second file is not read: then the inverse series Y and the magnitudes A, B are new numbers; every definition that a theorem names stays the same."""
import sys, os, re, struct, lzma, bisect, hashlib, math, subprocess, tempfile, time, zipfile
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor, as_completed
sys.set_int_max_str_digits(0); REC, BLK, S = 0x32544346, 0x42544346, 64; LIM = 1900 * 10 ** 6; MARK = '\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0b\x0c\x0e'      # ends of the lines that are made again
LIN = re.compile(r'^(?:noncomputable )?def (?:c(\d+)_)?(\w+) : [^=]*:= (.*)$'); OLDE = re.compile(r'^(def E\w+ : List \(Nat × Nat\) := )\n$', re.M); ROW = re.compile(r'^theorem L(\w+) : FCPU\.L1 (?:\S+\.)?K10 (?:\S+\.)?K7 (?:\S+\.)?K\d+ (\S+)\.c\d+_pc ', re.M)
z = lambda v: str(v) if v >= 0 else '(%d)' % v; ints = lambda s: [int(v) for v in re.findall(r'-?\d+', s)]


# ---- records of the codec
def parse(b, p):
    mg, n = struct.unpack_from('<II', b, p); assert mg == REC; e = p + 8 + n; q = p + 8; k, = struct.unpack_from('<I', b, q); name = b[q + 4:q + 4 + k].decode(); q += 4 + k; sha = b[q:q + 64].decode(); q += 64; k, = struct.unpack_from('<I', b, q); sk = b[q + 4:q + 4 + k].decode('utf-8'); q += 4 + k
    t, = struct.unpack_from('<I', b, q); q += 4; tubes = b[q:q + 3 * t]; q += 3 * t; k, = struct.unpack_from('<I', b, q); core = b[q + 4:q + 4 + k]; q += 4 + k; k, = struct.unpack_from('<I', b, q); second = b[q + 4:q + 4 + k]; assert q + 4 + k == e
    return dict(name=name, sha=sha, sk=OLDE.sub(lambda m: m.group(1) + '\x0b', sk), tubes=tubes, core=core, second=second)


def record(r):
    s = r['sk'].encode('utf-8'); nm = r['name'].encode(); b = struct.pack('<I', len(nm)) + nm + r['sha'].encode() + struct.pack('<I', len(s)) + s + struct.pack('<I', len(r['tubes']) // 3) + r['tubes'] + struct.pack('<I', len(r['core'])) + r['core'] + struct.pack('<I', len(r['second'])) + r['second']; return struct.pack('<II', REC, len(b)) + b


# ---- blocks
def block(rs):
    m = struct.pack('<I', len(rs)); t = b''
    for r in rs: nm, s = r['name'].encode(), r['sk'].encode('utf-8'); m += struct.pack('<HHIII', len(nm), len(r['tubes']) // 3, len(r['core']), len(r['second']), len(s)) + nm + r['tubes'] + bytes.fromhex(r['sha']); t += s
    x = lzma.compress(struct.pack('<I', len(m)) + m + t, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, filters=[dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME, dict_size=1 << 24)]); return struct.pack('<II', BLK, len(x)) + x + b''.join(r['core'] for r in rs), b''.join(r['second'] for r in rs)


def unblock(c, s):
    mg, k = struct.unpack_from('<II', c, 0); assert mg == BLK; b = lzma.decompress(c[8:8 + k]); n, = struct.unpack_from('<I', b, 0); t = 4 + n; cnt, = struct.unpack_from('<I', b, 4); q, pc, ps, out = 8, 8 + k, 0, []
    for _ in range(cnt):
        ln, nt, lc, ls, lt = struct.unpack_from('<HHIII', b, q); q += 16; nm = b[q:q + ln].decode(); q += ln; tb = b[q:q + 3 * nt]; q += 3 * nt; sha = b[q:q + 32].hex(); q += 32; out.append(dict(name=nm, sha=sha, sk=b[t:t + lt].decode('utf-8'), tubes=tb, core=c[pc:pc + lc], second=s[ps:ps + ls] if s is not None else b'')); t += lt; pc += lc; ps += ls
    return out


class Data:
    def __init__(s, d): s.d = d; s.ix = [l.split('\t') for l in lzma.open(d + '/index.tsv.xz', 'rt').read().splitlines()]; s.first = [r[0] for r in s.ix]; s.f = {}; s.memo = {}

    def part(s, kind, no, i):
        k = '%s-%s.zip' % (kind, no)
        if k not in s.f: s.f[k] = zipfile.ZipFile(s.d + '/' + k)
        return s.f[k].read('%06d' % i)

    def block(s, i, second=True):
        if (i, second) not in s.memo:
            if len(s.memo) > 24: s.memo.clear()
            r = s.ix[i]; s.memo[i, second] = unblock(s.part('core', r[1], i), s.part('second', r[2], i) if second else None)
        return s.memo[i, second]

    def get(s, name, second=True):
        i = bisect.bisect_right(s.first, name) - 1
        for r in s.block(i, second) if i >= 0 else []:
            if r['name'] == name: return r
        raise KeyError('no module %s in these tables' % name)


# ---- rectangles of a tube out of the constant terms and the sizes of its centre series
def polQ(c, x):
    if not c: return Q(0), Q(0)
    a, b = polQ(c[1:], x); n, m, e = c[0]; return a * x + Q(n, 2 ** e), b * x + Q(m, 2 ** e)


def devQ(c, x, h, M):
    if not c: return Q(0), Q(0)
    a, b = polQ(c[1:], x); d, f = devQ(c[1:], x, h, M); return abs(a) * h + d * M, abs(b) * h + f * M


def rectangles(vc, pc0, h0, rad, cs):
    """T (scale 2^40, rounded outwards); for a pair (vc = third polynomial of its curve) also the bound R of the two roots and the widths w.  cs[j] = (constant term, sum of all sizes) for the real and the imaginary part"""
    nu = len(cs); cE = lambda j, b: cs[j][b][0]; rE = lambda j, b: cs[j][b][1] - abs(cE(j, b)) + rad[b][j]; sz = lambda j: abs(cE(j, 0)) + rE(j, 0) + abs(cE(j, 1)) + rE(j, 1)

    def fit(cc, r, e): C = (cc * 2 ** 40 + 2 ** (S - 1)) >> S; return C, -((-(abs(cc * 2 ** 40 - C * 2 ** S) + (r + e) * 2 ** 40)) >> S)
    if vc is None: return 0, [], [fit(cE(j, 0), rE(j, 0), 0) + fit(cE(j, 1), rE(j, 1), 0) for j in range(nu)]
    n0, n1 = sz(0), sz(1); R = (n0 + math.isqrt(n0 * n0 + 4 * n1 * 2 ** S)) // 2 + 2; TT, ww = [fit(cE(2, 0), rE(2, 0), 0) + fit(cE(2, 1), rE(2, 1), 0)], []; m, h = Q(pc0, 2 ** S), Q(h0, 2 ** S); M = abs(m) + h; q, d = polQ(vc, m), devQ(vc, m, h, M); r1 = ()
    for k in (0, 1): C = round(q[k] * 2 ** 40); r1 += (C, math.ceil(abs(q[k] * 2 ** 40 - C) + (d[k] + Q(R, 2 ** S)) * 2 ** 40))
    TT.append(r1)
    for a in range(3, nu, 2): w = -((-(sz(a + 1) * R)) >> S); ww.append(w); TT.append(fit(cE(a, 0), rE(a, 0), w) + fit(cE(a, 1), rE(a, 1), w))
    return R, ww, TT


_vc = {}


def curve_poly(heads, sk):
    m = re.search(r'^import (\S+\.(?:Meet|Curve)\.\S+)$', sk, re.M)
    if not m: return None
    if not _vc:
        for part in open(heads, encoding='utf-8').read().split('\x02')[1:]:
            n, t = part.split('\n', 1); v = re.search(r'def (?:vcm|vc) : List DC := \[(.*)\]', t)
            if v: _vc[n] = [(int(a), int(b), int(e)) for a, b, e in re.findall(r'\(\(?(-?\d+)\)?, \(?(-?\d+)\)?, (\d+)\)', v.group(1))]
    return _vc[m.group(1)]


# ---- texts
def texts(D, codec, heads, rs, core=False):
    """records -> (name, sha256 wanted, text or None, fault)"""
    tubes = [r for r in rs if r['tubes']]; rows = [r for r in rs if not r['tubes'] and '\x09' in r['sk']]; got = {}; fault = {}

    def run(mode, recs, *more):
        with tempfile.NamedTemporaryFile(prefix='tables') as f:
            f.write(b''.join(record(r) for r in recs)); f.flush(); p = subprocess.run([codec, mode, heads, f.name] + list(more), capture_output=True, text=True); return p.stdout.split('\n')[:-1], (p.stderr.strip() or 'ended with code %d' % p.returncode) if p.returncode else ''

    def each(mode, first, recs, *more):
        """all together; when that ends with a fault, one by one, so that only the faulty file is named"""
        out, err = run(mode, first + recs, *more)
        if not err: return out
        out = []
        for r in recs:
            o, e = run(mode, first + [r], *more)
            if e: fault[r['name']] = e
            else: out += o
        return out
    for part in [tubes[k:k + 16] for k in range(0, len(tubes), 16)]:
        for l in each('lines', [], part, *(['core'] if core else [])): m, i, *v = l.split('\t'); got.setdefault(m, {})[int(i)] = v
    if rows:
        need, good = {}, []
        for r in rows:
            try: need.update({m.group(2): D.get(m.group(2), False) for m in ROW.finditer(r['sk'])}); good.append(r)
            except KeyError as ex: fault[r['name']] = 'its tube is lacking: %s' % ex
        for l in each('rows', [need[n] for n in sorted(need)], good) if good else []: m, lab, N, E = l.split('\t'); got.setdefault(m, {})[lab] = (N, E)
    for r in rs:
        try:
            L = r['sk'].split('\n'); F = {}; one = len(r['tubes']) == 3 and '\ndef pc : ' in r['sk']; G = got.get(r['name'], {}); C = {}
            if r['tubes']:
                for l in L:
                    m = LIN.match(l)
                    if m: F[m.group(1), m.group(2)] = m.group(3)
                for i, (X, Y, A, B, cs, holds) in G.items():
                    if holds != '1': raise ValueError('the inequality of the check does not hold in tube %d' % i)
                    k = None if one else str(i); C[k] = {'\x01': X, '\x02': Y, '\x0c': X, '\x0e': Y, '\x03': A, '\x04': B, '\x08': F[k, 'rR']}
                    if not one: rR = ints(F[k, 'rR']); rI = rR if F[k, 'rI'] == '\x08' else ints(F[k, 'rI']); c = [int(v) for v in cs.split()]; c = [((c[4 * j], c[4 * j + 1]), (c[4 * j + 2], c[4 * j + 3])) for j in range(len(c) // 4)]; R, w, T = rectangles(curve_poly(heads, r['sk']), ints(F[k, 'pc'])[0], ints(F[k, 'h'])[0], (rR, rI), c); C[k].update({'\x05': '[%s]' % ', '.join('(%s)' % ', '.join(z(v) for v in t) for t in T), '\x06': z(R), '\x07': '[%s]' % ', '.join(z(v) for v in w)})
            for n, l in enumerate(L):
                if l and l[-1] in MARK:
                    m = LIN.match(l); L[n] = l[:-1] + (G[m.group(2)[1:]][l[-1] == '\x0b'] if l[-1] in '\x09\x0b' else C[m.group(1)][l[-1]])
            yield r['name'], r['sha'], '\n'.join(L), ''
        except Exception as ex: yield r['name'], r['sha'], None, fault.get(r['name'], '%s: %s' % (type(ex).__name__, ex))


_D = {}


def names(a):
    return [(r['name'], r['sha']) for r in Data(a[0]).block(a[1], False)]


def work(a):
    data, codec, heads, i, pat, every, out, core = a
    if data not in _D: _D[data] = Data(data)
    D = _D[data]; rs = [r for k, r in enumerate(D.block(i, not core)) if (not core or r['tubes']) and (i + k) % every == 0 and (not pat or re.search(pat, r['name']))]; ok, bad, made = 0, [], []
    for n, sha, t, f in texts(D, codec, heads, rs, core):
        if core: ok += t is not None; bad += [(n, f)] if t is None else []; continue
        b = t.encode('utf-8') if t is not None else b''; h = hashlib.sha256(b).hexdigest() if t is not None else '-'; made.append((n, h))
        if h != sha: bad.append((n, f or 'other bytes')); continue
        ok += 1
        if out: p = '%s/%s.lean' % (out, n.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b)
    return ok, bad, made


def scan(fn):
    o, p, n = [], 0, os.path.getsize(fn)
    with open(fn, 'rb') as f:
        while p < n: f.seek(p); mg, k, ln = struct.unpack('<III', f.read(12)); assert mg == REC, fn; o.append((f.read(ln).decode(), fn, p, 8 + k)); p += 8 + k
    return o


def packblock(L):
    rs = []
    for _, fn, p, k in L:
        with open(fn, 'rb') as f: f.seek(p); rs.append(parse(f.read(k), 0))
    return (rs[0]['name'], len(rs)) + block(rs)


def pack(recs, data, size, lanes):
    A = {}; dup = 0
    for fn in recs:
        for r in scan(fn): dup += r[0] in A; A.setdefault(r[0], r)
    N = sorted(A); B = [[A[n] for n in N[k:k + size]] for k in range(0, len(N), size)]; os.makedirs(data, exist_ok=True); out = {'core': [-1, 0, None], 'second': [-1, 0, None]}; ix = []; print('modules', len(N), 'twice', dup, 'blocks', len(B), flush=True)

    def put(kind, i, b):
        o = out[kind]
        if o[2] is None or o[1] + len(b) > LIM:
            if o[2]: o[2].close()
            o[0] += 1; o[1] = 0; o[2] = zipfile.ZipFile('%s/%s-%02d.zip' % (data, kind, o[0]), 'x', zipfile.ZIP_STORED)
        o[2].writestr(zipfile.ZipInfo('%06d' % i, (1980, 1, 1, 0, 0, 0)), b); o[1] += len(b) + 120; return '%02d' % o[0]
    with ProcessPoolExecutor(lanes) as ex:
        for first, n, c, s in ex.map(packblock, B, chunksize=1): ix.append((first, put('core', len(ix), c), put('second', len(ix), s), str(n)))
    for o in out.values(): o[2] and o[2].close()
    with lzma.open(data + '/index.tsv.xz', 'wt', preset=9) as f: f.write(''.join('\t'.join(r) + '\n' for r in ix))
    print('packed', len(N), 'modules', {k: sum(os.path.getsize('%s/%s' % (data, f)) for f in os.listdir(data) if f.startswith(k)) for k in ('index', 'core', 'second')})


def main():
    m, *a = sys.argv[1:]
    if m == 'pack': return pack(a[:-3], a[-3], int(a[-2]), int(a[-1]))
    if m == 'one':
        data, codec, heads, out, name = a[:5]; codec = os.path.abspath(codec); core = a[5:6] == ['core']; D = Data(data)
        try: r = D.get(name, not core)
        except KeyError as ex: sys.exit(ex.args[0])
        (n, sha, t, f), = texts(D, codec, heads, [r], core)
        if t is None: sys.exit('%s: %s' % (n, f))
        b = t.encode('utf-8'); same = hashlib.sha256(b).hexdigest() == sha; p = '%s/%s.lean' % (out, n.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b); print(n, 'the same bytes' if same else 'new numbers in Y, A, B (without the second file)' if core else 'OTHER BYTES'); return 0 if same or core else 1
    if m == 'names':
        with ProcessPoolExecutor(int(a[1])) as ex:
            for L in ex.map(names, [(a[0], i) for i in range(len(Data(a[0]).ix))]): sys.stdout.write(''.join('%s\t%s\n' % x for x in L))
        return 0
    data, codec, heads = a[:3]; codec = os.path.abspath(codec); out = a[3] if m == 'all' else None; r = a[4:] if m == 'all' else a[3:]; lanes = int(r[0]); raw = open(r.pop(1), 'w') if m == 'sums' else None; pat = r[1] if len(r) > 1 and r[1] != '-' else ''; every = int(r[2]) if len(r) > 2 else 1; D = Data(data); t0 = time.time(); ok, bad = 0, []
    with ProcessPoolExecutor(lanes) as ex:
        J = [ex.submit(work, (data, codec, heads, i, pat, every, out, m == 'core')) for i in range(len(D.ix))]
        for k, j in enumerate(as_completed(J)):
            x, y, z = j.result(); ok += x; bad += y
            if raw: raw.write(''.join('%s\t%s\n' % v for v in z))
            if (k + 1) % 200 == 0: print('%d of %d blocks, %d the same, %d not, %.0f s' % (k + 1, len(J), ok, len(bad), time.time() - t0), flush=True)
    if raw: raw.close()
    for b in bad[:50]: print('NOT THE SAME', *b)
    print('END', ok, 'files whose check holds with the new numbers,' if m == 'core' else 'texts the same bytes,', len(bad), 'not, %.0f s' % (time.time() - t0)); return 1 if bad else 0


if __name__ == '__main__': sys.exit(main())
