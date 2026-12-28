#!/bin/bash
# starts the helper that writes fresh records; R = folder kb of the kit
set -u; R=$1; unset PYTHONPATH; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONWARNINGS=ignore HL_NEW=1 R
exec "${PYTHON:-python3}" -B $R/pm/ff_server_h2_v1.py
