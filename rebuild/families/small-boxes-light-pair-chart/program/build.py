"""build.py: compiles a C file of this folder once, beside it (or, when this folder can not be written, in the folder for temporary files) and loads it"""
import ctypes, os, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
def library(name, *flags):
    if os.access(HERE, os.W_OK): d = HERE
    else: d = os.path.join(tempfile.gettempdir(), 'small-boxes-%d' % os.getuid()); os.makedirs(d, mode=0o700, exist_ok=True); assert os.stat(d).st_uid == os.getuid()
    so = os.path.join(d, name + '-lib.so')
    if not os.path.exists(so): part = '%s.%s' % (so, os.urandom(6).hex()); subprocess.run([os.environ.get('CC', 'cc'), '-O2', *flags, '-shared', '-fPIC', '-o', part, os.path.join(HERE, name + '.c'), '-lm'], check=True); os.replace(part, so)
    return ctypes.CDLL(so)
