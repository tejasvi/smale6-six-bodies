#
# last line: SEARCH {json}
import sys, os, time, json; sys.dont_write_bytecode = True
_H = os.path.dirname(os.path.abspath(__file__)); K_ = _H + '/../second/'; sys.path[:0] = [K_, _H + '/../base', _H]
import polish_v6s as R, cellv1 as C
PPC = {6: 9, 8: 9, 10: 5, 12: 3, 14: 2}; CPC = {6: 2, 8: 2, 10: 1, 12: 1, 14: 1}
def load():
    import builtins, io; p = K_ + 'emit_c41_smallT_v1.py'; s = open(p).read()
    for a, b, n in (("[c[\"clusters\"][i:i + 2] for i in range(0, len(c[\"clusters\"]), 2)]", "[c[\"clusters\"][i:i + S9_CPC] for i in range(0, len(c[\"clusters\"]), S9_CPC)]", 1), ("c0 = ci * 2\n", "c0 = ci * S9_CPC\n", 1)): assert s.count(a) == n, (a, s.count(a)); s = s.replace(a, b)
    o = builtins.open; builtins.open = lambda f, *a, **k: io.StringIO(s) if f == p and not a and not k else o(f, *a, **k)
    try: E = R.load(p)
    finally: builtins.open = o
    E.S9_CPC = 2; return E
def main(cell, out, ladder):
    E = load(); sg, t0, dt, v0, dv = C.box(cell); T0 = time.time(); C0 = time.process_time(); tries = []; ok = None
    for sp in ladder.split(','):
        K, Kd = map(int, sp.split(':')); E.G.K = K; E.G.M.KC = K; s0 = time.time()
        try: c, m = E._cert_leaf_worker((str(t0), str(dt), str(v0), str(dv), sg, Kd))
        except Exception as e: c, m = None, 'EXC ' + repr(e)[:100]
        tries.append((sp, 'PASS' if c is not None else str(m)[:70], round(time.time() - s0, 1)))
        if c is not None:
            src = out + '/src'; os.makedirs(src, exist_ok=True); ID = 'S9' + cell; E.S9_CPC = CPC.get(K, 1)
            E.emit_smallT_tile_lean(ID, sg, dict(kind='leaf', t0=t0, dt=dt, v0=v0, dv=dv, cert=c), src, kd=Kd, pairs_per_chunk=PPC.get(K, 2), use_nkb=True)
            sys.argv = ['x', '--out-dir', src]; E._mark_noncomputable_out_dir(); ok = sp
            if K >= 11:      # the struct module needs more kernel steps than the default limit
                s = src + "/C41T_S9%s_P0S.lean" % cell; L = open(s).read().split("\n"); i = max(k for k, x in enumerate(L) if x.startswith("open ")); L.insert(i + 1, "set_option maxHeartbeats 0"); open(s, "w").write("\n".join(L))
            break
        if str(m) in ('okBot', 'base', 'okTop'): break     # not a question of the orders
    print('SEARCH ' + json.dumps(dict(cell=cell, ok=ok, tries=tries, wall=round(time.time() - T0, 1), cpu=round(time.process_time() - C0, 1))), flush=True)
if __name__ == '__main__': main(*sys.argv[1:4])
