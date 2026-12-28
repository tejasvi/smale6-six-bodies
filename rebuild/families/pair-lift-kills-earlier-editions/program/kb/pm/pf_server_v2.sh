#!/bin/bash
# starts the helper that writes narrow records of the whole pair (letter z); R = folder kb of the kit
set -u; R=$1; unset PYTHONPATH; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONWARNINGS=ignore HL_NEW=1 R
exec "${PYTHON:-python3}" -B $R/pm/pf_server_v2.py
