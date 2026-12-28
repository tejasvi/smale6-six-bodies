# processor_note.sh : the published last digits of most files of this folder need a processor with AVX-512. make.sh reads this file before the call that writes the text.
if ! env -u NPY_DISABLE_CPU_FEATURES -u OPENBLAS_CORETYPE "${PYTHON:-python3}" -c '
import sys
try: from numpy._core._multiarray_umath import __cpu_features__ as f
except ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f
sys.exit(0 if f.get("X86_V4") or f.get("AVX512F") else 1)'
then export NO_AVX512=1; echo "make.sh: this processor has no AVX-512. Files that were made with it need it: here they come out with other last digits (another SHA-256), or the program stops with \"Illegal instruction\". See README.md" >&2; fi
