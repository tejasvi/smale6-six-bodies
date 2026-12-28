#!/usr/bin/env python3
"""fz_conv_room_v1.py SRC NP LIST.. the form of a box is chosen by a float twin that goes up to .999 of the inner radius (ROOM);
at tubes whose outer radii are widened one unknown by itself the twin errs by up to 2 percent (c052/s4q0 fsj: 5 of 150 pair boxes refused by Lean at .978 .. .998), so FZROOM2 (.965) is the limit there; boxes with one zero keep the old one.  A box that no form passes stays in the old form (slower, true).  FZROOM1=0 FZROOM2=0: every box in the old form (the mending step of task_tri_g10.sh: only the refused modules).
Needs FWZPIN = zenv/zpin."""
import os, sys, subprocess
Z = os.environ['FWZPIN']; sys.path[:0] = [Z]; a = sys.argv[1:]
import fz_float_v5 as FL, fz_conv_v5 as C
STD = {k: min(v, float(os.environ.get('FZROOM1', '1'))) for k, v in FL.ROOM.items()}; LOW = {k: min(v, float(os.environ.get('FZROOM2', '.965'))) for k, v in STD.items()}; choose0 = FL.choose
def choose(P, O, KP, KO, N, *b, **k): FL.ROOM = LOW if N == 20 else STD; return choose0(P, O, KP, KO, N, *b, **k)
C.FL.choose = choose
if __name__ == '__main__':
    C.main(a[0], int(a[1]), a[2:]); sys.stdout.flush()
    if os.environ.get('K71F', '1') == '1' and os.path.exists(Z + '/k71fast_conv_v1.py'):
        r = subprocess.run([sys.executable, '-B', Z + '/k71fast_conv_v1.py'] + a, stderr=subprocess.STDOUT)
        if r.returncode: print('k71fast: STOPPED rc %d, the kills not yet rewritten stay in the old form' % r.returncode)
