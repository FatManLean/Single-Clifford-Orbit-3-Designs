"""Puts the shared helpers of this repository on the import path: Every_Prime/checks (line_tests, gram_and_step,
explicit_state) and Every_Prime/code/explicit_correction (construct)."""
import sys
from pathlib import Path
_H = Path(__file__).resolve().parents
for d in (_H[2]/'checks', _H[1]/'explicit_correction'):
    if str(d) not in sys.path: sys.path.insert(0, str(d))
CHECKS = _H[2]/'checks'
CORE = _H[1]/'core_transfer'
