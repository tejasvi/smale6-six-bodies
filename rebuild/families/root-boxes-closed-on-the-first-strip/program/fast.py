"""Runs a writer with a compiled core in place of three of its functions (same whole-number arithmetic, same text, about ten times faster)."""
import ast
import builtins
import hashlib
import os
import subprocess
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, 'tm2_core')
REPLACE = ('k1_pass', 'partA', 'q_ok_split')
HELPERS = ('getd', '_tvars', 'run3P', 'fmOKP', '_lit_tm', '_s8', 'lit_ball', 'tm3_ext', '_reads_of')
WATCH = REPLACE + HELPERS
FP_REF = {'k1_pass': {'a90a44a97c9d34ff'}, 'partA': {'a99e9ac1cc9532cb'}, 'q_ok_split': {'a51940e8eefb88e5', 'a3e4bd64a603585f'},
          'getd': {'b193a030d8125669'}, '_tvars': {'43fbaa4540ecf2d4'}, 'run3P': {'eb8b2b9f44501f47'}, 'fmOKP': {'a434fda8ba98126b'},
          '_lit_tm': {'61c1179231de70d1'}, '_s8': {'bdaa6e0dcc78bc2b'}, 'lit_ball': {'b5324b6a11fb1dd4'},
          'tm3_ext': {'0b03ba5b812ff88e'}, '_reads_of': {'e399769604b5c2bf'}}
LIB_SHA = {os.path.join(HERE, 'tm2mir_v1.py'): '42058e5dbaefcf60',
           os.path.join(HERE, 'gk_tm2_v1.py'): 'aac2c803d72a19f8',
           os.path.join(HERE, 'gk_aa_v1.py'): '6b71265f8288b628'}
STATS = dict(mode=None, why=[], c_k1=0, c_partA=0, c_qs=0, py_k1=0, py_partA=0, py_qs=0, fallback={})
G = {}
SEEN = {}
ORIG = {}
CORE = {}


def _canon(x):
    if isinstance(x, ast.AST):
        parts = [type(x).__name__]
        for f in x._fields:
            v = getattr(x, f, None)
            if v is None or (isinstance(v, list) and not v):
                continue
            parts.append('%s=%s' % (f, _canon(v)))
        return '(' + ' '.join(parts) + ')'
    if isinstance(x, list):
        return '[' + ','.join(_canon(y) for y in x) + ']'
    return repr(x)


def fp_ast(node):
    return hashlib.sha256(_canon(node).encode()).hexdigest()[:16]


def bind(g):
    G.clear()
    G['g'] = g


def hook(name, fn, fp=None):
    SEEN[name] = fp
    if name not in REPLACE:
        return fn
    ORIG[name] = fn
    new = {'k1_pass': k1_pass_d, 'partA': partA_d, 'q_ok_split': q_ok_split_d}[name]
    return new


def _sha16(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16]


def _ready():
    if STATS['mode'] is not None:
        return STATS['mode'] == 'core'
    why = []
    g = G.get('g', {})
    for nm in WATCH:
        if SEEN.get(nm) is None:
            why.append('%s not defined at module level' % nm)
        elif SEEN[nm] not in FP_REF.get(nm, ()):
            why.append('%s source %s not validated %s' % (nm, SEEN[nm], sorted(FP_REF.get(nm, ()))))
    for p_, w_ in LIB_SHA.items():
        try:
            if _sha16(p_) != w_:
                why.append('%s sha16 changed' % p_)
        except OSError:
            why.append('%s missing' % p_)
    M = g.get('M')
    if M is None or getattr(M, 'RCP2', None) is not False:
        why.append('M.RCP2 is not False')
    if g.get('UCHART'):
        why.append('--uchart')
    a0 = g.get('ARGV0', [])
    for f_ in ('--tmlit', '--poison'):
        if f_ not in a0:
            why.append('%s off' % f_)
    for f_ in ('--dbg', '--audit'):
        if f_ in a0:
            why.append('%s on' % f_)
    if M is not None and getattr(getattr(M, 'T', None), 'SC', None) != 1 << 80:
        why.append('SC != 2^80')
    STATS['why'] = why
    STATS['mode'] = 'python' if why else 'core'
    if why:
        sys.stderr.write('the plain program runs, not the core (%s)\n' % '; '.join(why[:6]))
    return not why


class NotSupported(Exception):
    pass


def _pairs(k):
    return [(s, t) for s in range(k) for t in range(s, k)]


PAIRS = {k: _pairs(k) for k in range(1, 9)}
SLOTMAX = 4096
LINEMAX = 16000000


class Core:
    def __init__(self, half, omgn):
        self.p = subprocess.Popen([EXE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        ln = self.p.stdout.readline()
        if not (ln.startswith('READY tm2_core_v3') or ln.startswith('READY tm2_core_v4')):
            raise RuntimeError('core did not start: %r' % ln)
        self._send('INIT 4 2 94 %d %d 0\n' % (half, omgn))
        ln = self.p.stdout.readline()
        if not ln.startswith('INITOK'):
            raise RuntimeError('INIT: %r' % ln)
        self.progs = {}
        self.lits = {}
        self.mids = {}
        self.nid = 0

    def _send(self, s):
        self.p.stdin.write(s)
        self.p.stdin.flush()

    def _expect(self, tag):
        ln = self.p.stdout.readline()
        if not ln.startswith(tag):
            raise RuntimeError('core: expected %s, got %r' % (tag, ln[:200]))

    def prog(self, steps):
        ent = self.progs.get(id(steps))
        if ent is not None and ent[0] is steps:
            return ent[1]
        if len(self.progs) >= 16:
            raise NotSupported('more than 16 programs')
        out = []
        for st in steps:
            s_ = st['slot']
            if type(s_) is not int or not 0 <= s_ < SLOTMAX:
                raise NotSupported('step slot %r' % (s_,))
            if st['kind'] == 'ce':
                rd = []
                out.append('S %d c %s' % (s_, _ser_tree(st['x'], rd)))
                if len(rd) > 4000:
                    raise NotSupported('step reading %d vars' % len(rd))
            else:
                x = st['x']
                if type(x) is not int or not 0 <= x < SLOTMAX:
                    raise NotSupported('rcp / sqrt source %r' % (x,))
                out.append('S %d %s %d' % (s_, 'r' if st['kind'] == 'rcp' else 'q', x))
        line = 'PROG %d %d %s\n' % (self.nid + 1, len(steps), ' '.join(out))
        if len(line) > LINEMAX:
            raise NotSupported('program line of %d bytes' % len(line))
        self.nid += 1
        pid = self.nid
        self._send(line)
        self._expect('PROGOK')
        self.progs[id(steps)] = (steps, pid)
        return pid

    def lits_id(self, lits, outs):
        ent = self.lits.get(id(lits))
        if ent is not None and ent[0] is lits:
            return ent[1]
        if len(outs) > 256:
            raise NotSupported('more than 256 literal slots')
        parts = []
        for s_ in outs:
            if type(s_) is not int or not 0 <= s_ < SLOTMAX:
                raise NotSupported('literal slot %r' % (s_,))
            L = lits[s_]
            parts.append('%d %s %s' % (s_, _ser_lit2(L[0]), _ser_lit2(L[1])))
        line = 'LITS %d %d %s\n' % (self.nid + 1, len(outs), ' '.join(parts))
        if len(line) > LINEMAX:
            raise NotSupported('literal line of %d bytes' % len(line))
        self.nid += 1
        lid = self.nid
        self._send(line)
        self._expect('LITSOK')
        if len(self.lits) >= 12:
            self.lits.pop(next(iter(self.lits)))
        self.lits[id(lits)] = (lits, lid)
        return lid

    def mids_id(self, mids):
        ent = self.mids.get(id(mids))
        if ent is not None and ent[0] is mids:
            return ent[1]
        if len(mids) > 512:
            raise NotSupported('more than 512 mids')
        parts = []
        for m, L in mids:
            if type(m) is not int or not 0 <= m < SLOTMAX:
                raise NotSupported('mid slot %r' % (m,))
            parts.append('%d V %s %s' % (m, _ser_mid3(L[0]), _ser_mid3(L[1])))
        line = 'MIDS %d 3 %d %s\n' % (self.nid + 1, len(mids), ' '.join(parts))
        if len(line) > LINEMAX:
            raise NotSupported('mids line of %d bytes' % len(line))
        self.nid += 1
        mid = self.nid
        self._send(line)
        self._expect('MIDSOK')
        if len(self.mids) >= 48:
            self.mids.pop(next(iter(self.mids)))
        self.mids[id(mids)] = (mids, mid)
        return mid

    def eval3(self, steps, lits, outs, mids, k, n, box, want):
        if type(n) is not int or not 13 <= n <= SLOTMAX or any(type(w) is not int or not 0 <= w < SLOTMAX for w in want):
            raise NotSupported('N %r or wanted slots outside the core range' % (n,))
        pid = self.prog(steps)
        lid = self.lits_id(lits, outs)
        mid = self.mids_id(mids) if mids is not None else -1
        getd = G['g']['getd']
        cs = [getd(box[0], t) for t in range(k)]
        hs = [getd(box[1], t) for t in range(k)]
        if any(type(v) is not int for v in cs + hs):
            raise NotSupported('non-integer box')
        self._send('EVAL3 %d %d %d %d %d 0 %s %s %d %s\n' % (pid, lid, mid, k, n, ' '.join(map(str, cs)), ' '.join(map(str, hs)),
                                                            len(want), ' '.join(map(str, want))))
        ln = self.p.stdout.readline()
        if not ln.startswith('R'):
            raise RuntimeError('EVAL3: %r' % ln[:200])
        env = {}
        np_ = len(PAIRS[k])
        P_ = PAIRS[k]
        while True:
            ln = self.p.stdout.readline()
            if not ln:
                raise RuntimeError('core died')
            if ln.startswith('V '):
                v = ln.split()
                s_ = int(v[1])
                x = list(map(int, v[2:]))
                w = 2 + k + np_
                env[s_] = (_tm_of(x[0:w], k, P_), _tm_of(x[w:2 * w], k, P_))
            elif ln.startswith('P '):
                env[int(ln.split()[1])] = None
            elif ln.startswith('Z '):
                pass
            elif ln.startswith('END'):
                return env


def _tm_of(x, k, P_):
    return (x[0], x[1:1 + k], dict(zip(P_, x[1 + k:1 + k + len(P_)])), x[-1])


def _ser_tree(t, rd):
    op = t[0]
    if op == 'var':
        if type(t[1]) is not int or not 0 <= t[1] < SLOTMAX:
            raise NotSupported('var %r' % (t[1],))
        rd.append(t[1])
        return 'v %d' % t[1]
    if op == 'cst':
        if len(t) == 2:
            return 'k %d' % int(t[1])
        return 'c %d %d' % (int(t[1]), int(t[2]))
    if op == 'icst':
        return 'i'
    if op == 'neg':
        return 'n ' + _ser_tree(t[1], rd)
    if op == 'conj':
        return 'j ' + _ser_tree(t[1], rd)
    if op in ('add', 'sub', 'mul'):
        return '%s %s %s' % ({'add': 'a', 'sub': 's', 'mul': 'm'}[op], _ser_tree(t[1], rd), _ser_tree(t[2], rd))
    raise NotSupported('ce op %r' % (op,))


def _ser_lit2(a):
    c, l, Q, e = a
    if any(l[i] != 0 for i in range(2, min(len(l), 4))):
        raise NotSupported('literal with a non-zero linear coefficient in dim 2 / 3')
    return '%d %d %d %d %d %d %d' % (c, l[0] if len(l) > 0 else 0, l[1] if len(l) > 1 else 0, Q.get((0, 0), 0), Q.get((0, 1), 0),
                                     Q.get((1, 1), 0), e)


def _q_orig(lits, h1, mids, b3, fs, steps, bad):
    if bad:
        return ORIG['q_ok_split'](lits, h1, mids, b3, fs, steps, bad)
    return ORIG['q_ok_split'](lits, h1, mids, b3, fs, steps)


def _ser_mid3(a):
    c, l, Q, e = a
    if len(l) < 3:
        raise NotSupported('mid with %d linear dims' % len(l))
    return ' '.join(map(str, [c, l[0], l[1], l[2]] + [Q.get(p, 0) for p in PAIRS[3]] + [e]))


def _core():
    if CORE.get('pid') != os.getpid():
        g = G['g']
        CORE['core'] = Core(g['HALF'], g['OMGN'])
        CORE['pid'] = os.getpid()
    return CORE['core']


_ATOMS = {}


def _atoms(fs):
    ent = _ATOMS.get(id(fs))
    if ent is not None and ent[0] is fs:
        return ent[1]
    w = sorted(set(a // 4 for f in fs for cl in f for a in cl))
    _ATOMS[id(fs)] = (fs, w)
    return w


def _fb(name, why):
    k_ = '%s: %s' % (name, why)
    STATS['fallback'][k_] = STATS['fallback'].get(k_, 0) + 1


def _eval3(name, *a):
    try:
        return _core().eval3(*a)
    except NotSupported as ex:
        _fb(name, str(ex))
        return None
    except Exception as ex:
        STATS['mode'] = 'python'
        STATS['why'] = ['core failure: %r' % (ex,)]
        sys.stderr.write('core failure %r: the rest of the run is Python\n' % (ex,))
        try:
            CORE['core'].p.kill()
        except Exception:
            pass
        return None


def k1_pass_d(lits, h1, b2):
    if not _ready():
        STATS['py_k1'] += 1
        return ORIG['k1_pass'](lits, h1, b2)
    g = G['g']
    env = _eval3('k1_pass', g['k1']['steps'], lits, g['OUTS'], None, 3, 94, b2, _atoms(g['FSK']))
    if env is None:
        STATS['py_k1'] += 1
        return ORIG['k1_pass'](lits, h1, b2)
    STATS['c_k1'] += 1
    hb = [g['getd'](b2[1], t) for t in range(3)]
    fm, FSK = g['fmOKP'], g['FSK']
    return [fm(env, FSK[c], hb) for c in range(g['NC'])]


def partA_d(lits, h1, b2):
    if not _ready():
        STATS['py_partA'] += 1
        return ORIG['partA'](lits, h1, b2)
    g = G['g']
    MID, MARGIN = g['MID'], g['MARGIN']
    env = _eval3('partA', g['STEPSA'], lits, g['OUTS'], None, 3, 94, b2, list(MID))
    if env is None:
        STATS['py_partA'] += 1
        return ORIG['partA'](lits, h1, b2)
    STATS['c_partA'] += 1
    mids = []
    for m in MID:
        z = env.get(m)
        if z is None:
            continue
        mids.append((m, ((z[0][0], z[0][1], z[0][2], z[0][3] + MARGIN), (z[1][0], z[1][1], z[1][2], z[1][3] + MARGIN))))
    return mids


def q_ok_split_d(lits, h1, mids, b3, fs, steps=None, bad=False):
    if not _ready():
        STATS['py_qs'] += 1
        return _q_orig(lits, h1, mids, b3, fs, steps, bad)
    g = G['g']
    st = g['STEPSB'] if steps is None else steps
    _have = set(m for m, _ in mids)
    if not g['_reads_of'](st, fs) <= _have:
        return [c_ for c_ in range(len(fs)) if fs[c_] != [[]]] if bad else False
    env = _eval3('q_ok_split', st, lits, g['OUTS'], mids, 4, g['N2'], b3, _atoms(fs))
    if env is None:
        STATS['py_qs'] += 1
        return _q_orig(lits, h1, mids, b3, fs, steps, bad)
    STATS['c_qs'] += 1
    hb = [g['getd'](b3[1], t) for t in range(4)]
    fm = g['fmOKP']
    if bad:
        return [c_ for c_, f in enumerate(fs) if f != [[]] and not fm(env, f, hb)]
    return all(fm(env, f, hb) for f in fs)


def core_cpu_s():
    C = CORE.get('core')
    if C is None or CORE.get('pid') != os.getpid():
        return 0.0
    try:
        f = open('/proc/%d/stat' % C.p.pid).read().rsplit(')', 1)[1].split()
        return (int(f[11]) + int(f[12])) / os.sysconf('SC_CLK_TCK')
    except Exception:
        return 0.0


def run(snap):
    """the program snap as if started directly, with the watched functions wrapped"""
    tree = ast.parse(open(snap, 'rb').read(), filename=snap)
    body = []
    for node in tree.body:
        body.append(node)
        if isinstance(node, ast.FunctionDef) and node.name in WATCH:
            stmt = ast.parse('%s = __fast__.hook(%r, %s, %r)' % (node.name, node.name, node.name, fp_ast(node))).body[0]
            for x in ast.walk(stmt):
                if hasattr(x, 'lineno'):
                    x.lineno = x.end_lineno = node.end_lineno
                    x.col_offset = x.end_col_offset = 0
            body.append(stmt)
    tree.body = body
    g = {'__name__': '__main__', '__file__': snap, '__builtins__': builtins, '__fast__': sys.modules[__name__]}
    bind(g)
    exec(compile(tree, snap, 'exec', dont_inherit=True), g)
