""
import os, sys
PARTS = []


def on(PL):
    if os.environ.get('CFFAST', '1') == '0' or PARTS: return PARTS
    D = PL.D; sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fast'))
    try:
        import vfast_v2 as VF; VF.on(D); PARTS.append(VF)
        if hasattr(PL.HL, 'EL'): VF.on_etail(PL.HL.EL); import efast_v2 as EF; EF.on(PL.HL.EL, D, VF); PARTS.append(EF)
        import dfast_v1 as DF; DF.on(D.CV); PARTS.append(DF)
        RS = getattr(PL, 'RS', None)
        if RS is not None and os.environ.get('RECFAST', '1') != '0': import recfast_v1 as RF; RF.on(RS.S2.T, RS.S2.C, RS.S2.CE, VF) and PARTS.append(RF)   
    except (ImportError, OSError) as q: print('FAST PARTS NOT LOADED:', q, file=sys.stderr); return PARTS
    old = D.Box.core

    def core(s, js, again):   
        try: return old(s, js, again)
        except OverflowError:
            s.kind = None; s.why = 'overflow'; s.sc = -60.
            if not hasattr(s, 'open'): s.open = []
            return None
    D.Box.core = core
    if os.environ.get('PK_ROWS') == '1':      # the later editions (letters y, w, z): row scale of the direction leaf
        import scale_on; scale_on.on(D)
    return PARTS
