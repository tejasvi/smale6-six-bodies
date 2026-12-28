#!/bin/bash
# starts the helper that tests boxes far from the circle; R = folder kb of the kit
set -u; R=$1; unset PYTHONPATH; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONWARNINGS=ignore HL_NEW=1 DZ_DEG=${DZ_DEG:-4} R
cd $R/pm; exec "${PYTHON:-python3}" -B $R/pm/cf_server_far_v1.py
