#!/bin/bash
# build.sh: the five C parts next to their sources; strict arithmetic (no fast math, no contraction), so every compiler gives the same digits
set -e
cd "$(dirname "$0")"; PY="${PYTHON:-python3}"; CC="${CC:-gcc}"
EXT="$("$PY" -c "import sysconfig; print(sysconfig.get_config_var('EXT_SUFFIX'))")"; INC="$("$PY" -c "import sysconfig; print(sysconfig.get_paths()['include'])")"
CF="-O3 -march=x86-64-v3 -fPIC -shared -w -fno-fast-math"
$CC $CF -fwrapv -I"$INC" ptmacc/_fastptm_c2.c -o "ptmacc/_fastptm$EXT"
$CC $CF -ffp-contract=off newtacc/cnewton_c2.c -lm -o newtacc/_cnewton_c2.so
$CC $CF -fwrapv -I"$INC" kernacc/_fptmkern_c2.c -o "kernacc/_fptmkern$EXT"
$CC $CF -fwrapv -ffp-contract=off -I"$INC" fitacc/_fastfit_c1.c -lm -o "fitacc/_fastfit$EXT"
$CC $CF -fwrapv -I"$INC" disjacc/_fastdj_c1.c -o "disjacc/_fastdj$EXT"
printf '{"objects": {"disjacc/_fastdj%s": "%s"}}\n' "$EXT" "$(sha256sum "disjacc/_fastdj$EXT" | cut -c1-16)" > BUILD_INFO.json
