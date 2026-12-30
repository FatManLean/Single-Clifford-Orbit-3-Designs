"""Run from the extracted root. Requires PyMuPDF. Does not run research code."""
from pathlib import Path
from hashlib import sha256
from io import BytesIO
from zipfile import ZipFile
import json,fitz,sys
assert __debug__
def digest(b): return sha256(b).hexdigest()
def old(n):return Path('history/v6' if n in ('START-HERE.txt','SHA256SUMS') else '.',n)
def confirm(m,read):
    lines=m.decode().splitlines()
    for line in lines:
        h,n=line.split('  ',1)
        assert digest(read(n))==h,n
    return len(lines)
if Path('SHA256SUMS').exists():
    print('Current manifest files',confirm(Path('SHA256SUMS').read_bytes(),lambda n:Path(n).read_bytes()))
assert confirm(old('SHA256SUMS').read_bytes(),lambda n:old(n).read_bytes())==252
print('V6 manifest verified')
doc=fitz.open(sys.argv[1] if len(sys.argv)>1 else 'Clifford-Research-V6-Complete.pdf')
assert len(doc)==104 and len(doc.embfile_names())==88
assert confirm(doc.embfile_get('Attachment-checksums.txt'),doc.embfile_get)==87
for n in doc.embfile_names():
    v=doc.embfile_get(n)
    if n in ['V6-Sources-and-Logs.zip','Attachment-checksums.txt']:continue
    if n=='Single-Clifford-Sources.zip':
        assert v==fitz.open('Single-Clifford-Supplement.pdf').embfile_get(n)
        continue
    if n=='Three-Corrections-replay.zip':
        z=ZipFile(BytesIO(v))
        for f in z.namelist():assert z.read(f)==Path('replay-4297',f).read_bytes()
        continue
    path=Path(n) if Path(n).is_file() else Path('extension',n)
    assert v==path.read_bytes(),path
for name in ('V6-Sources-and-Logs.zip','Clifford-Fast-4327.zip'):
    z=ZipFile(BytesIO(doc.embfile_get(name)))
    assert z.testzip() is None
    for n in z.namelist():
        path=old(n) if name.startswith('V6') else Path('speed',n)
        assert z.read(n)==path.read_bytes(),path
    print('PDF archive matches extracted files',name,len(z.namelist()))
count=0
for p in sorted(Path('extension').glob('receipt_*.json')):
    r=json.loads(p.read_bytes());k=r['p'];q=r['check']
    assert q['PASS'] and q['full_support'] and q['p']==k
    assert q==json.loads(Path(f'extension/check_{k}.log').read_bytes().splitlines()[-1])
    data=Path(f'extension/cert_{k}.json').read_bytes()
    assert digest(data)==r['sha256'] and json.loads(data)['p']==k
    count+=1
assert count==40
print('All 88 attachments intact. All 40 extension receipts agree with files and logs.')
checked=0
for start,n in [(2,'Single-Clifford-Supplement.pdf'),(57,'Certificate-4327.pdf'),(63,'directional/Directional.pdf'),(70,'phase-mean/Phase-Averages.pdf'),(79,'signed/Signed-Correlations.pdf'),(87,'product/Joint-Residuals.pdf'),(97,'lift/Explicit-Correction.pdf')]:
    source=fitz.open(n)
    for i,page in enumerate(source):
        merged=doc[start-1+i]
        assert page.get_text()==merged.get_text(),(n,i)
        assert page.get_pixmap().samples==merged.get_pixmap().samples,(n,i)
        checked+=1
assert checked==100
print('All 100 source pages match the 104-page PDF in text and rendered appearance.')
print('Assembly and data integrity only. This does not establish mathematical correctness.')
