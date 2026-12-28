# processor_note_v2.sh  : for a folder that chooses the AVX-512 routines of numpy's library itself (OPENBLAS_CORETYPE=SkylakeX). On a processor without AVX-512 such a program ends with "Illegal instruction"
# and no other word. In make.sh BEFORE the call that writes the text ("exec" may stay):
#     . "$(dirname "$0")/program/processor_note_v2.sh"
# With AVX-512 nothing happens. Without: one sentence on the error channel and NO_AVX512=1 for the program, which can then leave the routines to the machine: the text comes out with other last digits and does not stop.
if ! env -u NPY_DISABLE_CPU_FEATURES -u OPENBLAS_CORETYPE "${PYTHON:-python3}" -c '
import sys
try: from numpy._core._multiarray_umath import __cpu_features__ as f
except ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f
sys.exit(0 if f.get("X86_V4") or f.get("AVX512F") else 1)'
then export NO_AVX512=1; echo "make.sh: this processor has no AVX-512. Files that were made with it need it: here they come out with other last digits (another SHA-256), or the program stops with \"Illegal instruction\". See README.md" >&2; fi
