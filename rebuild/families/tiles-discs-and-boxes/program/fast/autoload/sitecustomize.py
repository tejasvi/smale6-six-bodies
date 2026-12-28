import builtins
import os
import sys

_here = os.path.dirname(os.path.abspath(__file__))
_tm = os.path.dirname(_here)

def _on(var, default='0'):
    return os.environ.get(var, default).strip().lower() not in ('', '0', 'off', 'no')

def _load(sub, name, call, *args):
    d = os.path.join(_tm, sub)
    sys.path.insert(0, d)
    try:
        return getattr(__import__(name), call)(*args)
    except Exception as ex:
        sys.stderr.write('tmaccel engine autoload: %s failed: %r\n' % (name, ex))
    finally:
        sys.path.remove(d)

_fp = os.environ.get('FASTPTM', '0').strip().lower()
if _fp == '2':
    _load('ptmacc', 'fastptm_v1', 'install_hook', os.environ.get('FASTPTM_MODE', '1'))
    _state = {'done': False}
    _prev_import = builtins.__import__

    def _ft_import(name, *a, **kw):
        mod = _prev_import(name, *a, **kw)
        if not _state['done'] and 'ptm_adisc_v1' in sys.modules and 'ptm_ref_v1' in sys.modules:
            _P = sys.modules['ptm_adisc_v1']
            if hasattr(_P, 'track') and hasattr(_P, 'base'):
                _state['done'] = True
                _load('ptmacc2', 'fasttrack_v7', 'install', _P, sys.modules['ptm_ref_v1'], sys.modules.get('ptm_pp_gen_v1'))
        return mod
    builtins.__import__ = _ft_import
elif _on('FASTPTM'):
    _load('ptmacc', 'fastptm_v1', 'install_hook')
if _on('FASTPTMK', '1') and 'fastptm_v1' in sys.modules:
    _load('kernacc', 'fastptm_kern_b1', 'install', sys.modules['fastptm_v1'])
if _on('FASTKRAW', '1'):
    _load('exactacc', 'fastkraw_v1', 'install_hook')
if _on('FASTDJ', '1'):
    _load('disjacc', 'fastdj_b1', 'install_hook')
if _on('FASTNEWTON', '1'):
    _load('newtacc', 'fastnewton_v1', 'install_hook')
if _on('FASTFIT', '1'):
    _load('fitacc', 'fastfit_b3', 'install_hook')
if _on('NECK_FASTMONO'):
    _load('fmacc', 'fastmono_b1', 'install_hook')
for _d in sys.path:
    _p = os.path.join(_d, 'sitecustomize.py')
    if _d and not os.path.abspath(_d).startswith(_tm + os.sep) and os.path.abspath(_d) != _tm and os.path.isfile(_p):
        with open(_p) as _f:
            exec(compile(_f.read(), _p, 'exec'), {'__name__': 'sitecustomize', '__file__': _p})
        break
