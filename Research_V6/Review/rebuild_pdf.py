from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
from io import BytesIO
import fitz,hashlib,json,math,csv
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from PIL import Image
import os
assert __debug__
Path('volume').mkdir(exist_ok=True)
path='Clifford-Research-V6-Complete.pdf'
class Original:
 def read(self,n):
  return Path('history/v6' if n in ('SHA256SUMS','START-HERE.txt') else '.',n).read_bytes()
 def namelist(self):
  return [l.split('  ',1)[1] for l in self.read('SHA256SUMS').decode().splitlines()]+['SHA256SUMS']
arc=Original()
def sha(b):return hashlib.sha256(b).hexdigest()
for line in arc.read('SHA256SUMS').decode().splitlines():
 h,n=line.split('  ');assert h==sha(arc.read(n))
def pdf(n):return fitz.open(stream=arc.read(n),filetype='pdf')
s=pdf('Single-Clifford-Supplement.pdf');c=pdf('Certificate-4327.pdf')
assert len(s)==55 and len(c)==3
ats={n:d.embfile_get(n) for d in [s,c] for n in d.embfile_names()}
ats['Three-Corrections-replay.zip']=ZipFile(BytesIO(ats['Single-Clifford-Sources.zip'])).read('appendices/Three-Corrections-replay.zip')
for n in ['results.csv','STATUS.txt','Clifford-Fast-4327.zip']:ats[n]=arc.read(n)
kit=ZipFile(BytesIO(ats['Clifford-Fast-4327.zip']))
assert kit.read('cert_4327.json')==arc.read('cert_4327.json')==ats['cert_4327.json']
rows=list(csv.DictReader(ats['results.csv'].decode().splitlines()))
assert [int(r['prime']) for r in rows]==[p for p in range(4339,5012,6) if all(p%k for k in range(2,math.isqrt(p)+1))] and len(rows)==40
for r in rows:
 p=int(r['prime']);cn=f'cert_{p}.json';rn=f'receipt_{p}.json'
 for n in [cn,rn]:ats[n]=arc.read('extension/'+n)
 a=json.loads(ats[cn]);b=json.loads(ats[rn]);q=b['check'];r['q']=q
 assert r['sha256']==b['sha256']==sha(ats[cn])
 assert p==q['p']==a['p']==b['p']==len(a['X']) and a['K']==52
 assert len(set(a['active']))==len(a['active'])==q['equations']==int(r['equations'])==(p+5)//6
 assert q==json.loads(arc.read(f'extension/check_{p}.log').splitlines()[-1])
 assert q['PASS'] and q['full_support'] and q['margin']==float(r['margin'])>0
 assert abs(.5-q['defect']-q['variation']-q['margin'])<1e-12
buf=BytesIO()
with ZipFile(buf,'w',ZIP_DEFLATED) as z:
 for n in arc.namelist():
  if not n.endswith('.pdf') and n.split('/')[-1] not in ats:z.writestr(n,arc.read(n))
ats['V6-Sources-and-Logs.zip']=buf.getvalue()
ats['Attachment-checksums.txt']=''.join(sha(b)+'  '+n+'\n' for n,b in sorted(ats.items())).encode()
for n,b in ats.items():
 if n.endswith('.zip'):assert ZipFile(BytesIO(b)).testzip() is None
for f,w in [('Reg','400Regular'),('Bold','700Bold')]:pdfmetrics.registerFont(TTFont(f,os.environ.get('INTER_'+f.upper(),'/usr/share/fonts/truetype/artifacts/inter/Inter_'+w+'.ttf')))
pdfmetrics.registerFont(TTFont('Mono',os.environ.get('MONO_FONT','/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf')))
b=BytesIO();can=Canvas(b,pagesize=(612,792))
ink='#142F48';teal='#00665E';slate='#41596C';tint='#E8F5F2'
def txt(x,y,t,size=10,font='Reg',color=ink,right=False):
 w=pdfmetrics.stringWidth(t,font,size)
 assert (x-w>=35 if right else x+w<=571),(t,x+w)
 can.setFont(font,size);can.setFillColor(HexColor(color));(can.drawRightString if right else can.drawString)(x,792-y,t)
def line(y):
 can.setStrokeColor(HexColor('#B7CDCC'));can.setLineWidth(.55);can.line(49,792-y,563,792-y)
def band(y,h,col=tint):
 can.setFillColor(HexColor(col));can.rect(49,792-y-h,514,h,fill=1,stroke=0)
def frame(p,title):
 txt(49,43,'FATMANLEAN     /     QUANTUM DESIGNS',9,'Bold',teal);txt(563,43,'CUMULATIVE EDITION    /    V6',9,'Bold',slate,True)
 line(54);line(742);txt(49,762,'Single Clifford orbits     /     Research draft for independent review',9,'Reg',slate)
 txt(563,762,str(p)+'   /   104',9,'Bold',teal,True)
 txt(49,98,title,24,'Bold')
def para(y,lines):
 for i,t in enumerate(lines):txt(49,y+i*16,t,10.4,'Reg',slate)
def title(y,t):txt(49,y,t,13,'Bold',teal)
frame(1,'Single Clifford orbit 3-designs')
txt(49,127,'Research supplement, certificates and analytical updates through V6',13,'Reg',teal)
band(153,77)
txt(62,175,'Scope of this edition',11,'Bold',teal)
txt(62,195,'The archived results cover prime dimensions from 5 through 5011. The later tests',10.4)
txt(62,211,'at larger primes are numerical. The existence question for all primes remains open.',10.4)
title(264,'Contents');txt(563,264,'PDF PAGES',9,'Bold',slate,True)
items=[('Original research supplement',2,56),('Full-support certificate at 4327',57,59),('Certificate guide and register through 5011',60,62),('V2    Directional corrections at a quartic phase',63,69),('V3    Phase averages and Newton directions',70,78),('V4    Signed character correlations',79,86),('V5    Joint residuals and cubic averages',87,96),('V6    An explicit correction at the chosen phase',97,104)]
for i,(t,a,e) in enumerate(items):
 y=296+33*i;line(y-21);txt(49,y,t,11,'Reg');txt(563,y,f'{a}–{e}',11,'Bold',teal,True)
line(540)
title(573,'Where to find the certificates')
para(598,['The 4297 proof begins on PDF page 14. Its replay files, the 4327 certificate and all','40 extension certificates are embedded in this PDF. Pages 60–62 explain how to','extract the files and list the verification results for each extension prime.'])
title(670,'Reading the original papers')
para(694,['The original pages retain their own numbering and earlier coverage statements.','Use the linked contents or PDF bookmarks to navigate the combined volume.'])
can.showPage()
frame(60,'Certificate files and replay guide')
para(128,['The register on the next two pages reports the 40 archived extension results. The','checksums, saved receipts and logs were compared during assembly. This edition','does not rerun the mathematical verifiers.'])
title(205,'What is attached')
for i,(a,l1,l2) in enumerate([
 ('4297','The proof and replay instructions are on PDF pages 14–22. Extract','Three-Corrections-replay.zip for the verifier and its three numerical centers.'),
 ('4327','Pages 57–59 contain the certificate proof. The file cert_4327.json matches','the copy in Clifford-Fast-4327.zip, which contains both verifiers.'),
 ('4339–5011','Each prime has a cert_P.json integer certificate and a receipt_P.json record,','where P is the prime. The results.csv attachment gives full SHA-256 digests.')]):
 y=233+59*i;line(y-15);txt(49,y+2,a,10,'Bold',teal);txt(136,y+2,l1,9.6);txt(136,y+18,l2,9.6)
line(395);title(425,'How to extract and check the files')
para(449,['Use the Attachments panel of a PDF reader that supports embedded files. Alternatively,','run these commands with Poppler installed in a directory containing the PDF.'])
band(482,74)
for j,t in enumerate(['mkdir -p files','pdfdetach -saveall -o files '+path,'cd files && sha256sum -c Attachment-checksums.txt']):txt(60,502+j*18,t,9,'Mono')
para(580,['For a sample replay, unpack Clifford-Fast-4327.zip into a directory called fast inside','files. From fast, run the command below. The accelerated verifier needs x86-64 Linux,','AVX-512 IFMA, Python, NumPy, SciPy and GCC with OpenMP. See the toolkit README','for the alternative verifier and full requirements.'])
txt(49,654,'python3 -B engine/verify.py ../cert_5011.json',10,'Mono',teal)
para(689,['Single-Clifford-Sources.zip preserves the original supplement materials. Additional','sources and logs are in V6-Sources-and-Logs.zip. The earlier GitHub certificate','collection is referenced in the supplement and is outside this archive.'])
can.showPage()
for j in [0,1]:
 part=rows[20*j:20*(j+1)]
 frame(61+j,'Certificate register   /   '+part[0]['prime']+'–'+part[-1]['prime'])
 para(127,['All 20 records on this page report a pass with full support. The last column shows','the first 12 hexadecimal characters of the corresponding certificate digest.'])
 band(165,28,ink)
 cols=[99,164,248,330,417,550]
 for x,head in zip(cols,['Prime','Equations','Radius','Variation','Margin','SHA-256 prefix']):txt(x,183,head,9,'Bold','#FFFFFF',True)
 for k,r in enumerate(part):
  q=r['q'];y=193+k*22.7
  if k%2==0:band(y,22.7,'#F0F6F6')
  for l,(x,t) in enumerate(zip(cols,[r['prime'],r['equations'],'%.3e'%q['radius'],'%.6f'%q['variation'],'%.6f'%q['margin'],r['sha256'][:12]])):
   txt(x,y+15,t,9.3,'Bold' if l==0 else 'Mono',teal if l==0 else ink,True)
 line(648)
 para(675,['Margin equals ½ minus the defect and variation bounds. The register rounds values for','display. The attached JSON files contain the integer witnesses and saved verification','records. Use the replay guide on page 60 to check a certificate independently.'])
 can.showPage()
can.save()
intro=fitz.open(stream=b.getvalue(),filetype='pdf')
d=fitz.open();toc=[];pages=[]
def add(doc,start,end,name):
 off=len(d);toc.append([1,name,off+1])
 d.insert_pdf(doc,from_page=start,to_page=end)
 for i in range(start,end+1):pages.append((doc,i))
 if doc!=intro:
  for l,t,p in doc.get_toc():
   if p>0:toc.append([l+1,t,p+off])
add(intro,0,0,'Contents and scope')
add(s,0,54,items[0][0]);add(c,0,2,items[1][0])
add(intro,1,3,items[2][0]);toc.extend([[2,'Register • 4339–4657',61],[2,'Register • 4663–5011',62]])
for k,n in enumerate(['directional/Directional.pdf','phase-mean/Phase-Averages.pdf','signed/Signed-Correlations.pdf','product/Joint-Residuals.pdf','lift/Explicit-Correction.pdf']):
 f=pdf(n);assert len(d)==items[k+3][1]-1;add(f,0,len(f)-1,items[k+3][0])
assert len(d)==104
for i,(_,a,e) in enumerate(items):d[0].insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(48,275+33*i,564,308+33*i),'page':a-1,'to':fitz.Point(0,0)})
d.set_toc(toc,collapse=1);d.set_metadata({'title':'Single Clifford orbit 3-designs | Complete research supplement and certificates through V6','author':'FatManLean research project','subject':'Cumulative research edition including certificate data through 5011'})
for n,blob in sorted(ats.items()):d.embfile_add(n,blob,filename=n,ufilename=n,desc=n)
path='volume/'+path
d.save(path,garbage=3,deflate=True)
out=fitz.open(path);assert len(out)==104 and set(out.embfile_names())==set(ats)
for n,blob in ats.items():assert out.embfile_get(n)==blob
preview=Image.new('RGB',(3*428,555),'white')
for i,(doc,j) in enumerate(pages):
 a=out[i];o=doc[j]
 assert a.get_text()==o.get_text(),i
 if doc!=intro:
  assert len(a.get_links())==len(o.get_links()),i
  assert a.get_pixmap().samples==o.get_pixmap().samples,i
 if i in [0,59,60]:
  pix=a.get_pixmap(matrix=fitz.Matrix(.698,.698));preview.paste(Image.frombytes('RGB',(pix.width,pix.height),pix.samples),([0,59,60].index(i)*428,0))
preview.save('volume/pages.png')
print(len(out),len(ats),len(out.get_toc()),Path(path).stat().st_size,part[0]['prime'])
