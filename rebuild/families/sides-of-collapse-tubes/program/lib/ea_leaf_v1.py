import sys, os, json; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import ea_side_v1 as E
from ea_side_v1 import z, XT, KR, IR, WD, digs
def rect_disc(T):
    Y0 = XT.gwiden(XT.gdataX(KR, WD, T.TS, T.cen[0]), T.rad[0] + T.rad[6]); kr, ki = (digs(w, len(T.TS))[0] for w in T.cen[0][0]); return kr, ki, int(XT.gmagN(IR, XT.gsub(IR, Y0, XT.gcstD(IR, kr, ki, 64)))) + 1
if __name__ == '__main__':
    F, SD, LS, PM = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]); D = '%s/CB2OS/%s' % (SD, LS); os.makedirs(D, exist_ok=True); buf, nm = [], 0; print('tube\tside\tclass\tkind\tmodule\ttheorem')
    def flush():
        global buf, nm
        if not buf: return
        nm += 1; mod = 'CB2OS.%s.L%02d' % (LS, nm); L = ['import CB2O.SideLeafV1'] + E.HDR[1:] + ['/-! # %s (coneBoth2 py/ea_leaf_v1.py, 2026-12-23; input 3 hRestAll via hR0): %d sides of plain discs above the bottom layer as leaves at T = 10^4. Standard axioms only. -/' % (mod, len(buf)), '']
        for i, T in buf: L += T; print('\t'.join(map(str, (i['tube'], i['side'], i['cls'], ('A', 'S1', 'S2')[i['kind']] if isinstance(i['kind'], int) else i['kind'], mod, i['ns'] + '.leaf'))))
        L += ['#print axioms %s.leaf' % i['ns'] for i, _ in buf] + ['']; open('%s/L%02d.lean' % (D, nm), 'w').write('\n'.join(L)); buf = []
    for l in open(F):
        if not l.strip(): continue
        rec = json.loads(l); T = E.Tube(rec)
        for sd in (0, 1):
            ns = 'CB2OS.%s_%d' % (rec['tube'], sd); i, L = E.side(rec, sd, ns); i['ns'] = ns
            if L is None or i['t0'] != T.box[4] - T.box[5]: print('\t'.join(map(str, (rec['tube'], sd, i['cls'], 'OPEN', '', '; '.join(i.get('why', ['starts below 1.3e-4'])))))); continue
            kr, ki, R = rect_disc(T); s = ('false', 'true')[sd]; k = L.index('end %s' % ns); assert L[k - 2] == 'end', L[k - 3:k + 1]
            L[k - 2:k - 2] = ['theorem hrect : rectChk K8 K8_lok wd ts6 c0 h0 c1 h1 c2 h2 cenSt radN %s %s %d = true := by decide +kernel' % (z(kr), z(ki), R), '',
                '/-- **the leaf of this side** -/', 'theorem leaf : RLF1.LeafCloseDXrG (10 ^ 4) (R0SE.E0K.tubeSide .%s %s K8 wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN) (R0SE.NonOwn.clsIdx .%s) :=' % (T.cls, s, T.cls),
                '  leaf_whole rfl (fun S j pos => killUp S j pos) hrect (by decide +kernel) (by decide) (by decide +kernel)', '']
            buf.append((i, L))
            if len(buf) >= PM: flush()
    flush()
