#!/usr/bin/env python3
""
import os
import subprocess
import sys

DEFAULT_EXE = '@KIT@/kb/src/s03/bin/cscore_v2_bundle.sh'  


def _ins_line(t):
    return ' '.join(str(v) for v in t) + '\n'


class Core:
    def __init__(self, exe=None):
        self.exe = exe or os.environ.get('CSC_EXE', DEFAULT_EXE)
        self.p = None
        self.dead = False
        self.nstart = 0
        self.stats = dict(node_ok=0, node_fail=0, node_unsure=0, chain_ok=0, chain_unsure=0, tnode_ok=0, tnode_unsure=0, err=0)
        self.why = {}
        self._start()

    def _start(self):
        self.nstart += 1
        self.p = subprocess.Popen([self.exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        ln = self.p.stdout.readline()
        if not ln.startswith('READY'):
            raise RuntimeError('core did not start: %r' % ln)
        self.progs = set()
        self.kprogs = set()
        self.parents = {}
        self.banner = ln.strip()

    def _send(self, s):
        self.p.stdin.write(s)
        self.p.stdin.flush()

    def _note(self, key, why):
        self.stats[key] = self.stats.get(key, 0) + 1
        w = '%s: %s' % (key, why)
        self.why[w] = self.why.get(w, 0) + 1

    def _fail(self, ex):
        self.stats['err'] += 1
        sys.stderr.write('cscore error: %r (restart %d)\n' % (ex, self.nstart))
        try:
            self.p.kill()
        except Exception:  # noqa: BLE001
            pass
        if self.nstart >= 4:
            self.dead = True
        else:
            self._start()

    def ensure_prog(self, name, ins, out):
        if name in self.progs:
            return
        self._send('PROG %s %d %d\n' % (name, len(ins), len(out)) + ''.join(_ins_line(t) for t in ins) +
                   ' '.join(str(v) for v in out) + '\n')
        ln = self.p.stdout.readline()
        if not ln.startswith('PROGOK'):
            raise RuntimeError('PROG failed: %r' % ln)
        self.progs.add(name)

    def ensure_kprog(self, name, ins):
        if name in self.kprogs:
            return True
        self._send('KPROG %s %d\n' % (name, len(ins)) + ''.join(_ins_line(t) for t in ins))
        ln = self.p.stdout.readline()
        if not ln.startswith('KPROGOK'):
            raise RuntimeError('KPROG failed: %r' % ln)
        self.kprogs.add(name)
        return 'KBAD' not in ln

    def ensure_parent(self, pid, cd, gR, gM, W, centre, rRp, rIp):
        if self.parents.get(pid) == (cd, gR, gM, W):
            return
        parts = ['PARENT %d %d %d %d %d' % (pid, cd, gR, gM, W)]
        for z in centre[:6]:
            for part in (z[0], z[1]):
                parts.append('%d %s' % (len(part), ' '.join(str(int(v)) for v in part)))
        parts.append(' '.join(str(int(v)) for v in rRp))
        parts.append(' '.join(str(int(v)) for v in rIp))
        self._send(' '.join(parts) + '\n')
        ln = self.p.stdout.readline()
        if not ln.startswith('PARENTOK'):
            raise RuntimeError('PARENT failed: %r' % ln)
        if len(self.parents) >= 4:
            self.parents.pop(next(iter(self.parents)))
        self.parents[pid] = (cd, gR, gM, W)

    def _read_block(self):
        out = {}
        while True:
            ln = self.p.stdout.readline()
            if not ln:
                raise RuntimeError('core died')
            t = ln.split()
            if not t:
                continue
            g = t[0]
            if g == 'END':
                return out
            if g == 'ST':
                out['st'] = t[1]
                out['why'] = ' '.join(t[2:])
            elif g == 'PF':
                out['pfail'] = int(t[1])
            elif g == 'TUNED':
                out['tuned'] = int(t[1])
            elif g == 'CHK':
                v = [int(x) for x in t[1:]]
                out['chk'] = list(zip(v[0::2], v[1::2]))
            elif g == 'RR':
                out['rR'] = [int(x) for x in t[1:]]
            elif g == 'RI':
                out['rI'] = [int(x) for x in t[1:]]
            elif g == 'X':
                j, part = int(t[1]), t[2]
                out.setdefault('X', [[None, None] for _ in range(6)])[j][0 if part == 're' else 1] = [int(x) for x in t[3:]]
            elif g == 'HU':
                out.setdefault('hu', [None] * 6)[int(t[1])] = [int(x) for x in t[2:6]]
            elif g == 'WK':
                out['WK'] = int(t[1])
            elif g == 'KS':
                out['kscale'] = [int(t[1]), int(t[2])]
            elif g == 'KT':
                out.setdefault('KT', [None, None])[0 if t[1] == 're' else 1] = (int(t[2]), int(t[3]), [int(x) for x in t[4:]])
            elif g == 'KWIDE':
                out['kwide'] = int(t[1])
            elif g == 'CB':
                v = [int(x) for x in t[1:]]
                out['contB'] = v[0]
                out['slR'] = v[1:7]
                out['slI'] = v[7:13]
            elif g == 'CW':
                out['cw'] = int(t[1])
            elif g == 'HD':
                out.setdefault('hd', []).append([int(x) for x in t[1:6]])
            elif g == 'A2':
                out['a2'] = [int(x) for x in t[1:5]]
            elif g == 'NZ':
                out['nz'] = (t[1] == '1', t[2] == '1')
            elif g == 'HB':
                out['hb'] = int(t[1])
            elif g == 'STAT':
                out['stat'] = t[1:]
            elif g == 'FL':
                out['fl'] = t[1:]
            elif g == 'H1':
                out.setdefault('h1', []).append([int(x) for x in t[1:6]])
            elif g == 'H2':
                out.setdefault('h2', []).append([int(x) for x in t[1:7]])
            elif g == 'TH':
                out.setdefault('th', []).append([int(x) for x in t[1:5]])
            elif g == 'TD':
                out['td'] = [int(x) for x in t[1:9]]
            elif g == 'TX':
                out.setdefault('tx', []).append((int(t[1]), t[2], int(t[3]), int(t[4]), [int(x) for x in t[5:]]))

    def _call(self, s, key):
        if self.dead:
            return None
        try:
            self._send(s)
            out = self._read_block()
        except (BrokenPipeError, RuntimeError, ValueError) as ex:
            self._fail(ex)
            return None
        st = out.get('st')
        if st in ('OK', 'FAIL'):
            self.stats['%s_%s' % (key, 'ok' if st == 'OK' else 'fail')] = self.stats.get('%s_%s' % (key, 'ok' if st == 'OK' else 'fail'), 0) + 1
            return out
        self._note('%s_unsure' % key if st == 'UNSURE' else 'err', '%s %s' % (st, out.get('why', '')))
        return None

    def node3(self, rows, kill, k, cfg, KW, pc, h, x0, y0, rescale, pid, path):
        cd, yd, gR, gM = cfg
        f = ['NODE3', rows, kill, str(k), str(cd), str(yd), str(gR), str(gM), str(KW), str(int(rescale)), '0', '0', '3', '1']
        f += [str(int(v)) for v in pc] + [str(int(v)) for v in h]
        for z in x0:
            f += [str(int(z[0])), str(int(z[1]))]
        for row in y0:
            for z in row:
                f += [str(int(z[0])), str(int(z[1]))]
        f += [str(int(pid)), str(len(path))]
        for a, hi in path:
            f += [str(int(a)), '1' if hi else '0']
        f += ['0', '0']
        return self._call(' '.join(f) + '\n', 'node')

    def chain(self, mode, hid, W, rows, cd, yd, gR, gM, pc, h, x0, y0, rR, rI, kk, r86, prog3, FR, kins2, outs2, src3, h1, h2):
        f = ['CHAIN', str(mode), str(hid), str(W), rows, str(cd), str(yd), str(gR), str(gM)]
        f += [str(int(v)) for v in pc] + [str(int(v)) for v in h]
        for z in x0:
            f += [str(int(z[0])), str(int(z[1]))]
        for row in y0:
            for z in row:
                f += [str(int(z[0])), str(int(z[1]))]
        f += [str(int(v)) for v in rR] + [str(int(v)) for v in rI]
        f += [str(int(kk)), str(int(r86)), prog3, str(len(FR)), str(len(kins2)), str(len(outs2)), str(len(src3)), str(len(h1)),
              str(len(h2))]
        s = ' '.join(f) + '\n' + ''.join(_ins_line(t) for t in FR) + ''.join(_ins_line(t) for t in kins2)
        s += ' '.join(str(int(v)) for v in outs2) + '\n' + ' '.join(str(int(v)) for v in src3) + '\n'
        s += ' '.join(str(int(v)) for v in h1) + '\n' + ' '.join(str(int(v)) for v in h2) + '\n'
        return self._call(s, 'chain')

    def tnode(self, hid, key, regs, dbpos):
        f = ['TNODE', str(hid)]
        for kx, ix in key:
            f += [str(int(kx)), str(int(ix))]
        f += [str(len(regs)), str(int(dbpos))] + [str(int(r)) for r in regs]
        return self._call(' '.join(f) + '\n', 'tnode')

    def fact(self, W, rows, kill, plain, gR, gM, cd, yd, pc, h, x0, y0, rR, rI, po):
        f = ['FACT', str(W), rows, kill, plain, str(gR), str(gM), str(cd), str(yd)]
        f += [str(int(v)) for v in pc] + [str(int(v)) for v in h]
        for z in x0:
            f += [str(int(z[0])), str(int(z[1]))]
        for row in y0:
            for z in row:
                f += [str(int(z[0])), str(int(z[1]))]
        f += [str(int(v)) for v in rR] + [str(int(v)) for v in rI] + [str(len(po))] + [str(int(v)) for v in po]
        return self._call(' '.join(f) + '\n', 'fact')

    def texport(self, hid, regs):
        return self._call('TEXPORT %d %d %s\n' % (hid, len(regs), ' '.join(str(int(r)) for r in regs)), 'texport')

    def cpu_s(self):
        if self.p is None:
            return 0.0
        try:
            f = open('/proc/%d/stat' % self.p.pid).read().rsplit(')', 1)[1].split()
            return (int(f[11]) + int(f[12])) / os.sysconf('SC_CLK_TCK')
        except Exception:  # noqa: BLE001
            return -1.0

    def close(self):
        try:
            self._send('QUIT\n')
            self.p.wait(timeout=10)
        except Exception:  # noqa: BLE001
            try:
                self.p.kill()
            except Exception:  # noqa: BLE001
                pass
