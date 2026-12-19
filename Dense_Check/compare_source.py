"""Check bundled inputs by default. Also accepts the unmodified original research ZIP."""
import ast
import hashlib
import json
import struct
import sys
from pathlib import Path
from zipfile import ZipFile

from check_dense import require


def compare(path):
    allowed = {
        'e42d9c04be12fd3fd61c7df00cec55be2ca38602fcf54c937de0950105946531',  # bundled subset
        '8d3f23e209604ade19f4223ad15218db481f438adaba011e98bb22c696b4c462',  # original
    }
    require(hashlib.sha256(path.read_bytes()).hexdigest() in allowed, 'ZIP digest')
    source = 'one_particle_research_v2/astra/'
    data = json.loads(Path(__file__).with_name('centers.json').read_text())
    count = 0
    with ZipFile(path) as z:
        table = json.loads(z.read(source+'prime_certificates_5_257.json'))
        require(len(table) == len(data) == 53, 'length')
        for r, orig in zip(data, table, strict=True):
            p, D = r['p'], r['D']
            require(p == orig['p'] and r['active'] == orig['variables'], 'provenance')
            prefix = source+f'prime_solutions/z_{p}'
            block = z.read(prefix+'.npy')
            require(block[:8] == b'\x93NUMPY\x01\x00', 'npy version')
            start = 10+int.from_bytes(block[8:10], 'little')
            header = ast.literal_eval(block[10:start].decode('ascii').strip())
            require(header == dict(descr='<f8', fortran_order=False, shape=(p,)), 'format')
            values = struct.unpack(f'<{p}d', block[start:])
            text = [float(line) for line in z.read(prefix+'.txt').splitlines()
                    if line.strip() and not line.startswith(b'#')]
            require(tuple(text) == values, 'text copy')
            for a, b in zip(values, r['x'], strict=True):
                num, den = a.as_integer_ratio()
                require(num*D == den*b, 'coordinate')
                count += 1
    print('PASS', len(data), 'vectors,', count, 'coordinates and all variable lists')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        raise SystemExit('usage: python3 -B compare_source.py [archive.zip]')
    compare(Path(sys.argv[1]) if len(sys.argv) == 2 else
            Path(__file__).with_name('source-vectors.zip'))
