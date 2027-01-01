"""Render and arrange diagnostic thumbnails. Fails on broken structure or missing text."""
import sys,subprocess,math
from pathlib import Path
from PIL import Image,ImageDraw
from pypdf import PdfReader
from collections import Counter
import os,reportlab
# Keep the Poppler font cache local. The final PDFs embed all their own fonts.
cache=Path("tmp/pdfs/fonts").resolve()
cache.mkdir(exist_ok=True,parents=True)
fonts=Path(reportlab.__file__).parent/"fonts"
conf=cache.parent/"fontconfig.xml"
conf.write_text(f"<fontconfig><dir>{fonts}</dir><cachedir>{cache}</cachedir></fontconfig>")
os.environ["FONTCONFIG_FILE"]=str(conf)
os.environ["XDG_CACHE_HOME"]=str(cache)

def sheet(files,target,nx,ny,sx,sy):
    for page,j in enumerate(range(0,len(files),nx*ny)):
        group=files[j:j+nx*ny]
        H=(sy+25)*math.ceil(len(group)/nx)
        panel=Image.new('RGB',(nx*(sx+8)+8,H+10),'#DCE6E6')
        draw=ImageDraw.Draw(panel)
        for i,f in enumerate(group):
            pic=Image.open(f).convert('RGB');pic.thumbnail((sx,sy),Image.Resampling.LANCZOS)
            x=8+(i%nx)*(sx+8);y=8+(i//nx)*(sy+25)
            panel.paste(pic,(x,y));draw.text((x,y+sy),f.stem,fill='#152943')
        panel.save(target.with_name(target.name+str(page+1)+'.png'))
def run(name):
    tmp=Path('tmp/pdfs')
    view=tmp/name
    view.mkdir(exist_ok=True)
    if name=='figures':
        files=sorted(Path('figures').glob('*.pdf'))
        pictures=[]
        for file in files:
            pic=view/file.stem
            subprocess.run(['pdftoppm','-singlefile','-png','-scale-to','760',str(file),str(pic)],check=True)
            pictures.append(pic.with_suffix('.png'))
        sheet(pictures,tmp/'fig',2,3,716,284)
        return
    file=tmp/(name+'.pdf')
    data=PdfReader(file)
    pts=[]
    count=Counter()
    for i,p in enumerate(data.pages):
        s=p.extract_text() or ''
        assert '??' not in s and len(s.strip())>30,(i+1,s)
        pts.append(f'{i+1} {len(s)} {s[0:80]!r}')
        for link in p.get('/Annots',[]):
            v=link.get_object()
            action=v.get('/A',{})
            if '/URI' in action:
                assert str(action['/URI']).startswith('https://')
                count['url']+=1
            if '/D' in action:
                assert str(action['/D']) in data.named_destinations,action
                count['internal']+=1
    (tmp/(name+'-pages.txt')).write_text('\n'.join(pts))
    print(name,len(pts),'pages',count,flush=True)
    view=tmp/(name+'-'+str(len(pts)))
    view.mkdir(exist_ok=True)
    subprocess.run(['pdftoppm','-png','-scale-to','960',str(file),str(view/'p')],check=True)
    pics=sorted(view.glob('p-*.png'),key=lambda p:int(p.stem.split('-')[1]))
    assert [int(p.stem.split('-')[1]) for p in pics]==list(range(1,len(pts)+1))
    sheet(pics,tmp/(name+'-sheet'),4,4,300,388)
if __name__=='__main__':
    for n in sys.argv[1:]:run(n)
