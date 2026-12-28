import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_leaf_v1 as E1
import eb_leaf_v2 as E

def lst(v):
    return '[%s]' % ', '.join(('%d' % x for x in v))

class Sym:

    def __init__(self):
        self.t = {'R': {}, 'E': {}, 'C': {}, 'K': {}}

    def get(self, k, pat):
        d = self.t[k]
        if pat not in d:
            d[pat] = len(d)
        return 'Sym.%s%d' % (k, d[pat])

def leaf(o, S, name, lab, rec, kill):
    o += ['namespace %s' % lab, ''] + E.leaf_defs(rec, kill, '')
    x = E1.exps(rec)
    cs = ['c_%d' % c['c'] for c in rec['classes']]
    assert len(cs) == 5
    o += ['theorem hr : rootF bx r = true := by decide +kernel', 'theorem he : (blkF e ec && ebContainOK r e ec) = true := by decide +kernel']
    o += ['theorem h%s : clsF bx r %s = true := by decide +kernel' % (c, c) for c in cs]
    L = '[%s]' % ', '.join(cs)
    o += ['theorem hd : (%s.all (fun c => D3PTM.EBD.ecOK (ebEC c)) && D3PTM.EBD.disjOKE (%s.map ebEC) ws) = true := by decide +kernel' % (L, L), 'theorem ok : ebRecDOK bx r e ec cs ws = true := rec_of_parts hr he %s hd' % ' '.join(('h' + c for c in cs))]
    (rc, rr), (bc, br) = (x['root'], x['blk'])
    o += ['theorem xr : r.cexp = %s ∧ r.rexp = %s := by decide +kernel' % (lst(rc), lst(rr)), 'theorem xe : e.cexp = %s ∧ e.rexp = %s := by decide +kernel' % (lst(bc), lst(br))]
    o += ['theorem x%s : %s.t.cexp = %s ∧ %s.t.rexp = %s := by decide +kernel' % (c, c, lst(p[0]), c, lst(p[1])) for c, p in zip(cs, x['cls'])]
    o += ['theorem symR : RootSym r := rootSym_of %s xr.1 xr.2' % S.get('R', (rc, rr)), 'theorem symE : BlkSym e := blkSym_of %s xe.1 xe.2' % S.get('E', (bc, br))]
    q = lambda n: '\n    '.join(('| exact %s' % t for t in n))
    o += ['theorem symC : ∀ c ∈ cs, ClsSym r c := by', '  intro c hc', '  simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc', '  rcases hc with rfl | rfl | rfl | rfl | rfl']
    o += ['  · exact clsSym_of %s xr.1 x%s.1 x%s.2' % (S.get('C', (rc, p[0], p[1])), c, c) for c, p in zip(cs, x['cls'])]
    o += ['theorem symK : ∀ c ∈ cs, KillSym r c := by', '  intro c hc', '  simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc', '  rcases hc with rfl | rfl | rfl | rfl | rfl']
    o += ['  · exact killSym_of %s xr.1 x%s.1' % (S.get('K', (rc, p[0])), c) for c, p in zip(cs, x['cls'])]
    o += ['', 'end %s' % lab, '']
