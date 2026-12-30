"""Independent numerical check. Use two Fourier transforms on a grid
of quadratic residues. No rounded-root table or integer products."""
import numpy as np
from pathlib import Path
from math import sqrt
for row in (Path(__file__).parent/'symmetry.txt').read_text().splitlines()[1:-1]:
    p,m,f=map(int,row.split())
    x=np.arange(p)
    sq=x*x%p
    w=np.exp((2j*np.pi/p)*(sq**2%p))
    M=F=0
    for r in x[1:]:
        z=np.zeros(p,complex)
        np.add.at(z,sq,w[x*r%p]*w.conj())
        M=max(M,abs(np.fft.fft(z))[int(pow(int(r),4,p)==1):].max())
        T=np.zeros((p,p),complex)
        v=w[:,None]*w.conj()*np.exp((2j*np.pi/p)*(r*x[:,None]*x%p))
        np.add.at(T,(sq[:,None],sq),v)
        F=max(F,abs(np.fft.fft2(T)).max())
    if not (0<m/2**16-M<2*p/2**16 and 0<f/2**48-F<8*p*p/2**16):
        raise ArithmeticError(p)
    print(p,'%.8f'%(M/p),'%.8f'%(F/p**1.5),'PASS')
