"""write_leaf.py: the text of a file K1OL.<family>.<kind>L<number> out of the tables of its kind and the program ptm_numbers."""
import os, re, subprocess, tempfile
import tube_tables as T, program_lines as PL
class Numbers:                              # ptm_numbers as a partner that answers line by line
    def __init__(s, kinds_text, prog):
        s.name, ln = PL.lines(kinds_text); s.f = tempfile.NamedTemporaryFile('w', suffix='.prog'); s.f.write(ln); s.f.flush(); s.p = subprocess.Popen([prog, s.f.name], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    def ask(s, d, dY, N, steps, cs, hs, x):
        s.p.stdin.write('%s %d %d %d %d %s %s\n' % (s.name, d, dY, N, steps, ' '.join(map(str, cs + hs)), ' '.join(repr(v / 4096) for v in x))); s.p.stdin.flush(); a = s.p.stdout.readline()
        if not a or a.startswith('NO'): raise SystemExit('ptm_numbers gave no answer')
        return list(map(int, a.split()))
    def close(s): s.p.stdin.close(); s.p.wait(); s.f.close()
class Leaves:
    """all leaves of one kind (one block)"""
    def __init__(s, block, kinds_of, prog):
        s.h, s.start, s.rad, s.nums, s.drops, s.dc, s.dy, s.esc = T.read_block(block); s.kinds_of, s.prog, s.ask = kinds_of, prog, {}; h = s.h; s.first = {}; k = 0
        for f, n, c in h['files']: s.first[f] = (k, n, c); k += n
        s.names = [x.split('\t') for x in h['names'].split('\n')]; s.NK, s.PY = T.positions(h['d'], h['dY']); pc = [p.count('#') for p in h['atoms']]; s.at_num = [0]; s.at_esc = [0]
        for i in range(h['n']): s.at_num.append(s.at_num[-1] + pc[s.pat(i)]); s.at_esc.append(s.at_esc[-1] + h['esc'][i])
    def pat(s, i): return s.h['pat'][i] if s.h['pat'] else 0
    def tube(s, i, cls):                    # coefficients, radii and conditions of record i
        h, n, m, NK = s.h, s.h['n'], s.h['m'], s.NK; km = h['classes'][cls][0]; tag, path, lab, box = s.names[i]; cs, hs = T.box_ints(box); N, st = h['points'][i] if isinstance(h['points'][0], list) else h['points']
        if km not in s.ask: s.ask[km] = Numbers(s.kinds_of(km), s.prog)
        a = s.ask[km].ask(h['d'], h['dY'], N, st, cs, hs, s.start[i::n]); dr = s.drops[i::n]; dc = s.dc[i::n]; dy = s.dy[i::n]; e = iter(s.esc[s.at_esc[i]:s.at_esc[i + 1]]); at = k = 0; C = []; Y = []
        for z, cnt, df, pos in ((0, m, dc, range(NK)), (1, m * m, dy, s.PY)):
            q = 0
            for u in range(cnt):
                d = a[at]; pr = a[at + 1:at + 1 + 2 * NK]; at += 1 + 2 * NK; sh = dr[k]; sh = 256 - sh if sh else 0; k += 1; p2 = d - sh
                for w in (0, NK):
                    v = [0] * NK
                    for j in pos: b = df[q]; q += 1; b = next(e) if b == 128 else b - 256 if b > 128 else b; v[j] = ((pr[w + j] << sh) + b) << p2
                    (Y if z else C).append(v)
        t = h['atoms'][s.pat(i)].split('#'); nu = s.nums[s.at_num[i]:s.at_num[i + 1]]; return dict(tag=tag, path=path, lab=lab, box=box, cs=cs, hs=hs, cen=C, rad=s.rad[i::n], inv=Y, atoms=''.join(x + (str(nu[j]) if j < len(nu) else '') for j, x in enumerate(t)))
    def text(s, number, want=None):
        k, n, c = s.first[number]; km, head, tail, rec = s.h['classes'][c]; mod = '%sL%04d' % (s.h['set'], number); o = [head]
        for i in range(n):
            r = s.tube(k + i, c); (want.append(r) if want is not None else None); o.append('-- %s %s leaf %s label %s box %s\n' % (r['tag'], s.h['kind'], r['path'], r['lab'], r['box'])); o.append(rec.replace('\x06', str(i)).replace('\x03', ', '.join(map(T.intlit, r['cs']))).replace('\x04', ', '.join(map(T.lit, r['hs']))).replace('\x05', T.tube_text(r['cen'], r['rad'], r['inv'], r['atoms'], s.h['m'])))
        return (''.join(o) + tail).replace('\x01', mod).replace('\x02', km)
    def close(s): [a.close() for a in s.ask.values()]
