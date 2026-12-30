"""Run the sparse checks in a fresh interpreter and compare reference output."""
import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check_inventory():
    check_manifest(ROOT, {
        '.zenodo.json',
        'CITATION.cff',
        'LICENSE',
        'PhaseChecks.py',
        'PhaseDesigns.pdf',
        'PhaseDesigns.tex',
        'Prime-Orbits.pdf',
        'Prime-Orbits.tex',
        'README.md',
        'SUBMISSION.md',
        'Universal-Proof-Status.pdf',
        'Universal-Proof-Status.tex',
        'audit.py',
        'audit.txt',
        'midpoint.py',
        'midpoint.txt',
        'replay.py',
        'verification.txt',
        'verify.py',
        'verify_extension.py',
        'verify_extension2.py',
        'extension2.txt',
        'seeds_ext2.json',
        'two_coordinate_check.py',
        'find_certificates.py',
        'diagnostics_ext.py',
        'diagnostics_ext.json',
        'diagnostics_ext.csv',
        'diagnostics_ext-summary.txt',
        'witnesses_ext.json',
        'witnesses_ext2_part1.json',
        'witnesses_ext2_part2.json',
        'witnesses.json',
        'Dense_Check/SHA256SUMS',
    })
    check_manifest(ROOT / 'Dense_Check', {
        'PROVENANCE.md',
        'README.md',
        'Second-Certificates.pdf',
        'Second-Certificates.tex',
        'centers.json',
        'check_dense.py',
        'compare_source.py',
        'crosscheck.py',
        'hybrid49/README.md',
        'hybrid49/astra/mixed_tests.py',
        'hybrid49/astra/mixed_tests_hybrid.py',
        'hybrid49/htables_49.json',
        'hybrid49/ope_fast.py',
        'hybrid49/orbit_labels.c',
        'hybrid49/replay49.py',
        'hybrid49/threshold.py',
        'mixed-tests.md',
        'results.txt',
        'source-vectors.zip',
    })


def check_manifest(folder, names):
    seen = set()
    for line in (folder/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        expected, name = line.split('  ', 1)
        if name not in names or name in seen:
            raise ValueError('unexpected entry in SHA256SUMS')
        seen.add(name)
        data = (folder/name).read_bytes()
        if not name.endswith(('.pdf', '.zip')):
            data = data.replace(b'\r\n', b'\n')
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError('checksum mismatch for '+name)
    if seen != names:
        raise ValueError('incomplete manifest')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extension', action='store_true',
                        help='also prove the 55 and 22 additional sparse certificates')
    args = parser.parse_args()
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
    print('All checks passed for 53 primes from 5 through 257.', flush=True)
    if args.extension:
        print('Running the 55 extension certificates', flush=True)
        subprocess.run([sys.executable, '-B', 'verify_extension.py'], cwd=ROOT, check=True)
        print('Running the 22 second-extension certificates', flush=True)
        subprocess.run([sys.executable, '-B', 'verify_extension2.py'], cwd=ROOT, check=True)
        print('PASS 130 distinct prime dimensions with integer certificates.')


if __name__ == '__main__':
    main()
