"""Run every verification in a fresh interpreter and compare reference output."""
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check_inventory():
    names = {'Prime-Orbits.pdf', 'Prime-Orbits.tex', 'README.md', 'audit.py',
             'audit.txt', 'midpoint.py', 'midpoint.txt', 'replay.py',
             'verification.txt', 'verify.py', 'witnesses.json'}
    seen = set()
    for line in (ROOT/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        expected, name = line.split('  ', 1)
        if name not in names or name in seen:
            raise ValueError('unexpected entry in SHA256SUMS')
        seen.add(name)
        data = (ROOT/name).read_bytes()
        if name.endswith(('.py', '.md', '.tex', '.json', '.txt')):
            data = data.replace(b'\r\n', b'\n')
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError('checksum mismatch for '+name)
    if seen != names:
        raise ValueError('incomplete manifest')


def main():
    check_inventory()
    print('Checksums PASS', flush=True)
    for src, log in [('verify.py', 'verification.txt'), ('midpoint.py', 'midpoint.txt'),
                     ('audit.py', 'audit.txt')]:
        print('Running', src, flush=True)
        result = subprocess.run([sys.executable, '-B', src], cwd=ROOT, check=True,
                                stdout=subprocess.PIPE, text=True)
        if result.stdout != (ROOT/log).read_text(encoding='ascii'):
            raise ValueError('output differs from '+log)
        print(src, 'PASS', flush=True)
    print('All checks passed for 53 primes from 5 through 257.')


if __name__ == '__main__':
    main()
