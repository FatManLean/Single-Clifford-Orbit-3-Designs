"""Replay 22 exact certificates for p = 1 (mod 3) from 1009 through 1297 with the original three modules.

Python 3.10+, standard library only. From the repository root run
    python3 -B verify_extension2.py
    python3 -B verify_extension2.py witnesses_ext2_part1.json 1009 1021
With no file it reads both witnesses_ext2_part1.json and witnesses_ext2_part2.json.
The first command requires full coverage. The second checks the specified
inclusive interval. A range may be supplied with the full file or a subset.

Second extension, generated with Claude for the FatManLean project. Same format,
support size and checks as verify_extension.py. See LICENSE (Apache 2.0).
"""
import argparse
import json
from math import isqrt
from pathlib import Path

import audit as au
import midpoint as mp
import verify as v

DEFAULT_DATA = [Path(__file__).with_name('witnesses_ext2_part1.json'),
                Path(__file__).with_name('witnesses_ext2_part2.json')]


def expected_primes():
    return [p for p in range(1009, 1298, 3)
            if all(p % k for k in range(2, isqrt(p) + 1))]


def load_records(path, lo=None, hi=None):
    primes = expected_primes()
    v.require(len(primes) == 22, 'unexpected number of extension primes')
    if lo is None and hi is None:
        lo, hi = primes[0], primes[-1]
    v.require(type(lo) is int and type(hi) is int and lo <= hi, 'invalid range')
    expected = [p for p in primes if lo <= p <= hi]
    v.require(expected, 'no extension primes in interval')
    data = []
    for one in (path if isinstance(path, list) else [path]):
        part = json.loads(one.read_text(encoding='utf-8'))
        v.require(type(part) is list, 'expected an array of records')
        data += part
    v.require(all(type(r) is dict and type(r.get('p')) is int for r in data),
              'missing or non-integer prime')
    keys = [r['p'] for r in data]
    v.require(keys == sorted(set(keys)) and set(keys) <= set(primes),
              'duplicate, out-of-order or unexpected prime')
    selected = [r for r in data if lo <= r['p'] <= hi]
    v.require([r['p'] for r in selected] == expected, 'missing extension prime')
    for r in selected:
        v.require(len(r['support']) == r['p']//6 + 12, 'unexpected support size')
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('path', nargs='?', type=Path, default=None)
    parser.add_argument('pmin', nargs='?', type=int)
    parser.add_argument('pmax', nargs='?', type=int)
    args = parser.parse_args()
    if (args.pmin is None) != (args.pmax is None):
        parser.error('specify both pmin and pmax, or neither')
    data = load_records(args.path or DEFAULT_DATA, args.pmin, args.pmax)
    primes = [r['p'] for r in data]
    print('p support rows monomials H motion_e-30 defect_e-28 variation_e-12 | midpoint_H | coefficients')
    for rec in data:
        p = rec['p']
        row = v.check(rec)
        H = mp.certify(p, rec)
        tri = au.triples(p, rec['support'])
        v.require(list(tri) == list(v.representatives(p)), 'ratio representatives')
        v.require(list(tri.values()) == list(v.polynomials(p, rec['support'])), 'coefficients')
        print(*row, '|', H, '| match', flush=True)
        del tri
    print('PASS', len(data), 'primes:', primes[0], 'to', primes[-1])


if __name__ == '__main__':
    main()
