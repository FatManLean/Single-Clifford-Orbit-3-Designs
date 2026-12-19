"""Reproduce the two sampled rank experiments in a fresh temporary directory."""
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCES = ('orbit_labels.c', 'threshold.py', 'htables_49.json', 'ope_fast.py',
           'astra/mixed_tests.py', 'astra/mixed_tests_hybrid.py')

def main():
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp / 'astra').mkdir()
        for name in SOURCES:
            copyfile(HERE / name, tmp / name)
        subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-std=c99',
                        'orbit_labels.c', '-o', 'orbit_labels'], cwd=tmp, check=True)
        env = dict(os.environ, OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1',
                   OMP_NUM_THREADS='1')
        subprocess.run([sys.executable, '-B', '-c', EXPERIMENT], cwd=tmp,
                       env=env, check=True)

EXPERIMENT = """
import numpy
from astra import mixed_tests, mixed_tests_hybrid
print('NumPy', numpy.__version__, 'd = 49, run seed = 62016, RNG seed = 62065', flush=True)
for program, target in [(mixed_tests, 14), (mixed_tests_hybrid, 16)]:
    result = program.run(49, seed=62016)
    expected = dict(d=49, factors=[49], B=161, M=16, lines=14,
                    lines_fib=target, mixed=target, all=16)
    if result != expected:
        raise ValueError((result, expected))
print('PASS sampled ranks at d = 49')
"""

if __name__ == '__main__':
    main()
