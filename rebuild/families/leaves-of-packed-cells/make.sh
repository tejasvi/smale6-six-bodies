#!/bin/bash
# bash make.sh MODULE OUT : the Lean text of one sheet file, for instance HpH2R.Xy6351.S0, to OUT/HpH2R/Xy6351/S0.lean
# PYTHON=... names another Python 3 (3.13 or newer); WAY=plain: without numpy
case "$2" in /*) o=$2;; *) o=$PWD/$2;; esac
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/make.py" "$1" "$o"
