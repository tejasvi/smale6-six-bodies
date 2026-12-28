#
# last line: SEARCH {json}
import sys, os, time, json; sys.dont_write_bytecode = True
_H = os.path.dirname(os.path.abspath(__file__)); K_ = _H + '/../second/'; sys.path[:0] = [K_, _H + '/../base', _H]
import polish_v5 as R, cellv1 as C
def main(cell, out, ladder):
    E = R.load(K_ + 'emit_c41_smallT_v1.py'); sg, t0, dt, v0, dv = C.box(cell); T0 = time.time(); C0 = time.process_time(); tries = []; ok = None
    for sp in ladder.split(','):
        K, Kd = map(int, sp.split(':')); E.G.K = K; E.G.M.KC = K; s0 = time.time()
        try: c, m = E._cert_leaf_worker((str(t0), str(dt), str(v0), str(dv), sg, Kd))
        except Exception as e: c, m = None, 'EXC ' + repr(e)[:100]
        tries.append((sp, 'PASS' if c is not None else str(m)[:70], round(time.time() - s0, 1)))
        if c is not None:
            src = out + '/src'; os.makedirs(src, exist_ok=True); ID = 'S9' + cell
            E.emit_smallT_tile_lean(ID, sg, dict(kind='leaf', t0=t0, dt=dt, v0=v0, dv=dv, cert=c), src, kd=Kd, use_nkb=True)
            sys.argv = ['x', '--out-dir', src]; E._mark_noncomputable_out_dir(); ok = sp; break
        if str(m) in ('okBot', 'base', 'okTop'): break     # not a question of the orders
    print('SEARCH ' + json.dumps(dict(cell=cell, ok=ok, tries=tries, wall=round(time.time() - T0, 1), cpu=round(time.process_time() - C0, 1))), flush=True)
if __name__ == '__main__': main(*sys.argv[1:4])
