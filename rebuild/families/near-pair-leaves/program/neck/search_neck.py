import os, runpy, sys
deps = sys.argv[1]
gen_py = sys.argv[2]
for p in (
    os.path.join(deps, 'nearw/core/ptmc1'),
    os.path.join(deps, 'nearw/core'),
    os.path.join(deps, 'nearw'),
    os.path.join(deps, 'near/core/ptmc1'),
    os.path.join(deps, 'near/core'),
    os.path.join(deps, 'near'),
):
    if os.path.isdir(p) and p not in sys.path:
        sys.path.insert(0, p)
sys.argv = [gen_py] + sys.argv[3:]
runpy.run_path(gen_py, run_name='__main__')
