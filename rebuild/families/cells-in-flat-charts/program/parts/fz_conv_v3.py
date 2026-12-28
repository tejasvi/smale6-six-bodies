#!/usr/bin/env python3
"""fz_conv_v3.py (name kept for the tasks task_cell_v4.sh and later;
arguments: the kills "HOLD or number 71 on every rotation" (C31K.kl_P, kl_Z, FWSG.K.trix_two) go to P5BF.K71FastV1 (one second instead of thirty).  K71F=0 leaves the second step out; if it stops, the old kills stay (true, slower)."""
import os, sys, subprocess
H = os.path.dirname(os.path.abspath(__file__)); a = sys.argv[1:]; sys.stdout.flush()
r = subprocess.run([sys.executable, '-B', H + '/fz_conv_v5.py'] + a)
if r.returncode: sys.exit(r.returncode)
if os.environ.get('K71F', '1') == '1' and os.path.exists(H + '/k71fast_conv_v1.py'):
    r = subprocess.run([sys.executable, '-B', H + '/k71fast_conv_v1.py'] + a, stderr=subprocess.STDOUT)
    if r.returncode: print('k71fast: STOPPED rc %d, the kills not yet rewritten stay in the old form' % r.returncode)
