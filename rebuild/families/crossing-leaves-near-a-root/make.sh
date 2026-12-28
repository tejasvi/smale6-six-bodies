#!/bin/bash
# make.sh MODULE OUT: the Lean text of MODULE at OUT/<its path>.lean; PYTHON = a Python with numpy and python-flint (default python3)
exec "${PYTHON:-python3}" -I -B program/make.py "$1" "$2"
