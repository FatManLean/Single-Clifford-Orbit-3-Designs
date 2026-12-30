"""Run the checks in a clean child process per check."""
from pathlib import Path
import argparse,subprocess,sys
here=Path(__file__).resolve().parent
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--small',action='store_true',help='degree, sign and quintic checks only')
    cli.add_argument('--audit',action='store_true',help='include the independent floating-point diagnostic')
    opt=cli.parse_args()
    scripts=['degree','sign','quintic']
    if not opt.small:scripts.append('check')
    if opt.audit:scripts.append('audit')
    for s in scripts:
        print('Running',s,flush=True)
        subprocess.run([sys.executable,'-B',str(here/(s+'.py'))],check=True)
    print('Requested checks passed.',flush=True)
