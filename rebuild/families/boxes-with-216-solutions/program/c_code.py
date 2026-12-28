"""The C files of this folder, compiled at the first call; BOX_C = a folder that holds NAME.so already (make.sh fills one)."""
import ctypes
import os
import subprocess
import sys
import tempfile
_lib = {}


def library(name):
    if name not in _lib:
        here = os.path.dirname(os.path.abspath(__file__))
        d = os.environ.get('BOX_C') or os.path.join(tempfile.gettempdir(), 'box_c_%s' % getattr(os, 'getuid', lambda: 0)())
        so = os.path.join(d, name + '.so')
        if not os.path.exists(so):
            os.makedirs(d, exist_ok=True)
            t = '%s.%d' % (so, os.getpid())
            for own in (['-march=native'], []):          # the processor's own instructions: speed, not digits
                r = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', t, os.path.join(here, name + '.c'), '-lm'], stderr=subprocess.PIPE)
                if r.returncode == 0:
                    break
            else:
                sys.exit(r.stderr.decode())
            os.replace(t, so)
        _lib[name] = ctypes.CDLL(so)
    return _lib[name]
