"""Publication checks for the marked-lines package."""
from pathlib import Path
import re
import tarfile
from hashlib import sha256
from subprocess import run
import sys

from marked_example import board,SMALL,WIDE,X
import marked_lines as ml
assert __debug__
root=Path(__file__).resolve().parent

def path_digest(module):
    return sha256(Path(module.__file__).read_bytes()).hexdigest()


def main():
    assert path_digest(ml.wk)=='033895e98d4710fbef1424b6a87e36874e93422c129912579c46f421fd90608a'
    assert path_digest(ml.stair_reader)=='cfae40767f2b9c95477a8811017d9c97a1e147cf5f930c277537976642bf2c8e'
    print('Both reader dependency hashes matched.')
    with tarfile.open(root/'marked-lines-arxiv.tar.gz','r:gz') as ar:
        assert ar.getnames()==['marked-lines.tex']
        tex=ar.extractfile(ar.getmembers()[0]).read()
    assert tex==(root/'marked-lines.tex').read_bytes()
    assert (root/'marked-lines.pdf').read_bytes().startswith(b'%PDF')
    tex=tex.decode()
    assert tex.count('\\begin{figure}')==4==tex.count('\\begin{tikzpicture}')
    print('One TeX file, four TikZ figures.')
    T,U=board()
    src=tex.split('\\begin{figure}')[1].split('\\end{figure}')[0]
    xy=re.findall(r'\\foreach \\x/\\y in \{([0-9/,]+)\}',src)
    groups=[{tuple(map(int,v.split('/'))) for v in lines.split(',')} for lines in xy]
    small,wide,vs,vw,extra=groups
    assert small|vs|extra==set(SMALL) and wide|vw==set(WIDE)
    assert vs|vw=={U[x,y][:2] for x in (5,11) for y in range(11)}
    assert extra=={U[x,2][:2] for x in (6,7,9,10)}
    ref=tex.split('\\begin{figure}')[3].split('\\end{figure}')[0]
    values=re.search(r'\\foreach \\y/\\l/\\r in \{([0-9/,]+)\}',ref).group(1)
    for e in values.split(','):
        j,l,r=map(int,e.split('/'))
        y=10-j
        L,Y,w,h=U[5,y]
        assert (6+l,6+r)==(L+w,U[11,y][0])
    print('Figure 1 partition and Figure 3 support endpoints agree with physical tiles.')
    sample=ml.encode(*X,T)
    assert sample.hex()=='4082008200084200802008401080100800'
    # Calculate all true deletion counts without the codec's scan or reducer.
    counts=[]
    for x in (5,7,8,11):
        column=sorted({t for (i,y),t in U.items() if i==x},key=lambda t:t[1])
        tips=[]
        for h in (2,3):
            w=6//h
            v=[t[0]%w for t in column if t[3]==h]
            tips.append(int(any(len(set(v[i:i+w]))==1 for i in range(len(v)-w+1))))
        counts.append(tips)
    assert counts==[[1,0],[0,1],[0,1],[1,0]]
    print('Table counts by column',counts)
    note=(root/'marked-lines.md').read_text()
    calls=re.findall(r'^python3 -B marked_lines.py (.+)$',note,re.M)
    responses=['accepted 31 kernel tiles','accepted 31 kernel tiles','accepted 4 kernel tiles','rejected','accepted 125 kernel tiles']
    assert len(calls)==len(responses)
    for args,expected in zip(calls,responses):
        p=run([sys.executable,'-B',str(root/'marked_lines.py'),*args.split()],
              capture_output=True,text=True,check=True)
        assert not p.stderr and p.stdout.strip()==expected
        print(args,expected)
    print('PASS')


if __name__=='__main__':main()
