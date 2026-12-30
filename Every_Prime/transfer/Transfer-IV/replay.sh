#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
export OPENBLAS_NUM_THREADS=3
unset PYTHONOPTIMIZE
g++ -std=c++20 -fopenmp -O3 -march=native -ffp-contract=off mark.cpp -o mark
python3 -B bounds.py
python3 -B small.py
python3 -B driver.py center5113-11-2.json mark
python3 -B verify.py
