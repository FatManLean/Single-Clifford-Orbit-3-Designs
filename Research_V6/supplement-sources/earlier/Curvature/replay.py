"""Full verification command, with no external input."""
import os
from pathlib import Path
from proof import verify
from path import continuation
from orbit import stabilizer
from six import six
if __name__=='__main__':
    os.chdir(Path(__file__).resolve().parent)
    verify()
    continuation()
    stabilizer()
    six()
    print('All new finite checks passed.')
