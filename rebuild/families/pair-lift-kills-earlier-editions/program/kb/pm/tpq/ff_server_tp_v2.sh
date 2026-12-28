#!/bin/bash
# starts the helper for records near the triple place; R = folder kb of the kit
set -u; R=$1; FFQ=$(cd "$(dirname "$0")" && pwd); export FFQ OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONWARNINGS=ignore HL_NEW=1 R
[ -n "${TP_HL_PROG:-}" ] && export HL_PROG=$TP_HL_PROG
export PYTHONPATH=$FFQ/tp
exec "${PYTHON:-python3}" -B $FFQ/ff_server_tp_v2.py
