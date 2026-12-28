"""small_files.py: the short modules beside the Taylor models of a line: its numbers (TLD), the tube over it (TI), and the equations of the
chart cut in segments of 256 terms (RowSeg)."""


def vec(xs):
    return '![' + ', '.join(str(int(x)) for x in xs) + ']'


def numbers(tb, name, P, SUF, maker):
    mod = f'{P}TLD{name}{SUF}'
    t = 'import CdegTube.Line\n\n'
    t += f'/-! # {mod} ({maker})\n\n'
    t += f'Line data of the C42iii chart tube {name} from {tb["file"]} (sha16 {tb["sha16"]}): em = {tb["em_n"]} / 2^34, h = {tb["tau_n"]} / 2^34,\n'
    t += f'rt = {tb["rt_m"]} * 2^{tb["rt_exp"]}, Taylor-model orders KV {tb["KV"]} / KJ {tb["KJ"]}. Rows: CDGTM.rowsC (CDGTMRows_cdeg_v1). -/\n\n'
    t += f'namespace {P}.TLD.{name}\n\n'
    t += '/-- the line data -/\ndef L : CdegTube.TLine where\n'
    t += f'  emN := {tb["em_n"]}\n  tauN := {tb["tau_n"]}\n  sE := {vec(tb["s_exp"])}\n  rM := {tb["rt_m"]}\n  rE := {tb["rt_exp"]}\n'
    for fld, key, part in (('xre', 'Xm', 0), ('xim', 'Xm', 1), ('vre', 'Vm', 0), ('vim', 'Vm', 1), ('wre', 'Wm', 0), ('wim', 'Wm', 1)):
        t += f'  {fld} := {vec([z[part] for z in tb[key]])}\n'
    t += f'\n/-- the Taylor-model orders -/\ndef KV : ℕ := {tb["KV"]}\ndef KJ : ℕ := {tb["KJ"]}\n\nend {P}.TLD.{name}\n'
    return t


def mat(M, p):
    assert len(M) == 11 and all(len(r) == 11 for r in M)
    return '![' + ', '.join('![' + ', '.join(str(int(z[p])) for z in row) + ']' for row in M) + ']'


def tube(tb, name, P, SUF, SP, maker):
    LD = f'{P}.TLD.{name}'; mod = f'{P}{name}{SUF}'; ns = f'{SP}{name}'
    t = f'import CdegTube.Chk\nimport {P}TLD{name}{SUF}\nimport CDGTMRows_cdeg_v1\nimport {mod}\n\n'
    t += f'/-! # {P}TI{name}{SUF} ({maker})\n\n'
    t += f'The decided tube instance of C42iii chart tube {name} on the generic layer CdegTube: preconditioner `Y0 + t Y1` from\n'
    t += f'{tb["file"]} (`Ym`, `Ym1`), Taylor-model data and facts from `{mod}` (namespace `{ns}`); one decided theorem per row.\n'
    t += '`tube`: the line is a tube at `r`; `tube_in`: also at `3/4 r` (inner instance). -/\n\n'
    t += f'set_option autoImplicit false\nset_option Elab.async false\n\nnamespace {P}.TI.{name}\n\nopen CdegTube\n\n'
    t += '/-- the decided instance -/\ndef d : TubeCD where\n'
    t += f'  KV := {LD}.KV\n  KJ := {LD}.KJ\n  tauN := {LD}.L.tauN\n  sE := {LD}.L.sE\n  rM := {LD}.L.rM\n  rE := {LD}.L.rE\n'
    t += f'  y0re := {mat(tb["Ym"], 0)}\n  y0im := {mat(tb["Ym"], 1)}\n'
    t += f'  y1re := {mat(tb["Ym1"], 0)}\n  y1im := {mat(tb["Ym1"], 1)}\n'
    t += f'  RV := {ns}.RV\n  bV := {ns}.bV\n  RJ := {ns}.RJ\n  bJ := {ns}.bJ\n  cB := {ns}.cB\n\n'
    t += 'theorem hS : ∀ i j : Fin 11, 0 ≤ 256 + d.sE j - d.sE i := by decide +kernel\n\n'
    for kind, dd in (('', 'd'), ('i', '(TubeCD.inner d)')):
        for c in ('V2', 'J'):
            for i in range(11):
                t += f'theorem {kind}chk{c}_{i} : {dd}.chk{c} {i} = true := by decide +kernel\n'
            t += f'\ntheorem {kind}h{c}c : ∀ i, {dd}.chk{c} i = true := by\n  intro i\n  fin_cases i\n  exacts [%s]\n\n' % (
                ', '.join(f'{kind}chk{c}_{i}' for i in range(11)))
    t += f'/-- **the tube** of C42iii chart line {name} at `r` -/\n'
    t += f'theorem tube : TubeUniq CDGTM.rowsC {LD}.L.em {LD}.L.h {LD}.L.cen {LD}.L.r :=\n'
    t += f'  d.outer_tube2 (by decide) _ _ {ns}.tmv {ns}.tmj {ns}.boxl hV2c hJc hS\n\n'
    t += f'/-- the tube of line {name} at `3/4 r` (interiority) -/\n'
    t += f'theorem tube_in : TubeUniq CDGTM.rowsC {LD}.L.em {LD}.L.h {LD}.L.cen (fun i => 3 / 4 * {LD}.L.r i) :=\n'
    t += f'  d.inner_tube2 (by decide) _ _ {ns}.tmv {ns}.tmj {ns}.boxl ihV2c ihJc hS\n\n'
    t += f'end {P}.TI.{name}\n\n#print axioms {P}.TI.{name}.tube\n'
    t += f'#print axioms {P}.TI.{name}.tube_in\n'
    return t


def lit(cf):
    return f'Int.ofNat (nat_lit {cf})' if cf >= 0 else f'Int.negSucc (nat_lit {-cf - 1})'


def segments(rows, k, segs, SEG, maker):
    mod = f'CDGTMRowSeg{k:02d}_cdeg_v1'; row = rows[k]; n = len(row)
    L = [f'import CdegC42iii.RowF{k}', '', 'set_option autoImplicit false', 'set_option Elab.async false',
         'set_option maxRecDepth 4000000', 'set_option maxHeartbeats 0', '',
         f'/-! # {mod} ({maker}): the C42iii chart row CdegC42iii.fK{k} ({n} terms) as {len(segs)} literal segments of <= {SEG} terms and the row identity hrow{k} -/',
         '', 'namespace CDGTM.RowSeg', '']
    for g, (a, b) in enumerate(segs):
        body = ',\n  '.join(f'(nat_lit {key}, {lit(cf)})' for key, cf in row[a:b])
        L.append(f'def sg{k}_{g} : List (ℕ × ℤ) := [{body}]')
        L.append('')
    rhs = f'sg{k}_{len(segs) - 1}'
    for g in reversed(range(len(segs) - 1)):
        rhs = f'sg{k}_{g} ++ ({rhs})'
    L.append(f'theorem hrow{k} : CdegC42iii.fK{k} = {rhs} := by decide +kernel')
    L += ['', 'end CDGTM.RowSeg', '', f'#print axioms CDGTM.RowSeg.hrow{k}', '']
    return '\n'.join(L)
