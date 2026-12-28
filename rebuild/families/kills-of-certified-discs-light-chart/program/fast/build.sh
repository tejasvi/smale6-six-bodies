#!/bin/bash
# build.sh: optional, only speed: the products of models (fast_models.c) and the exact centre polynomials (fast_series.cpp), the same bits and the same whole numbers; needs gcc, g++ and the header files of the Python that runs the program
set -eu; cd "$(dirname "$0")"; gcc -O2 -mavx2 -mfma -ffp-contract=off -shared -fPIC -I"$(python3 -c 'import sysconfig; print(sysconfig.get_paths()["include"])')" -o fast_models.abi3.so fast_models.c; g++ -std=c++17 -O2 -ffp-contract=off -shared -fPIC -pthread -o fast_series.so fast_series.cpp; echo built
