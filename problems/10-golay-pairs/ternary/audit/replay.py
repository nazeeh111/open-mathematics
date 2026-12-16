"""Run with python3 -B replay.py. Replay small weights and check successful layouts."""
from verify import member, record, hitset, FILES, WEIGHTS
from itertools import product
from pathlib import Path
from subprocess import check_output, run, PIPE
from tempfile import TemporaryDirectory
import os, resource, sys

def prefixes(hits):
    # Use all row orientations, with no dependence on either prefix normalizer.
    result=set()
    for pair in hits:
        D=pair[0][-1]
        for perm,a,b in product(range(2),repeat=3):
            word={D:0}
            for row,rev in enumerate((a,b)):
                for site in pair[perm^row][1:-1]:
                    t=D-site if rev else site
                    k=2*min(t,D-t)
                    word[k]=word.get(k,0)|(1<<(2*row+(2*t>D)))
            seq=tuple(word[k] for k in sorted(word))
            for i in range(1,len(seq)+1):
                result.add((int(i==len(seq)),i,*seq[:i]))
    return ''.join(' '.join(map(str,x))+'\n' for x in sorted(result))

def edit(src,before,after):
    assert src.count(before)==1,before
    return src.replace(before,after)

def filtered(src,name):
    # The ONLY change to search decisions is a filter on arm words before expansion.
    header='''
#include <iostream>
#include <set>
#include <vector>
std::set<std::vector<int>> allowed[2];
void read_words(){
    int done,n;
    while(std::cin>>done>>n){
        std::vector<int> p(n);
        for(int& m:p) std::cin>>m;
        allowed[done].insert(p);
    }
}
'''
    src=edit(src,'    '+('tcp::run();' if name=='first' else 'run();'),
             '    read_words(); '+('tcp::run();' if name=='first' else 'run();'))
    if name=='first':
        for final,m in [(1,'k'),(0,'m')]:
            s=f'auto r=a.next({m},'+('true' if final else 'false')+');'
            src=edit(src,s, f'''std::vector<int> p(a.layer+1,a.layer+1+a.last);
            p.push_back({m}); if(!allowed[{final}].count(p))continue;
            '''+s)
    else:
        for final,stable in [(1,'stable'),(0,'next')]:
            s='w.add(f.layers,m);impose(w,f,'+stable
            src=edit(src,s,f'''std::vector<int> p(f.layers);
            for(int j=4;j<n;j++)p.at(w.age[j]-1)|=1<<w.arm[j];
            p.back()=m; if(!allowed[{final}].count(p))continue;
            '''+s)
    return header+src

def main(tmp):
    os.environ['TMPDIR']=str(tmp)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    for path in FILES+[f'ternary/records/{n}-{w}.txt' for n in ['first','second'] for w in WEIGHTS]:
        if path.startswith('ternary/'):
            p=tmp/Path(path).relative_to('ternary')
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_text(member(path))
    for path in ['catalog.py','squares.py']:
        print(check_output([sys.executable,'-B',tmp/path],cwd=tmp,text=True),end='')
    exe=tmp/'run'
    def build(source,unaligned):
        (tmp/'test.cpp').write_text(source)
        flags=['-DUNALIGNED'] if unaligned else []
        run(['c++','-O2','-std=c++17','-fsanitize=undefined','-fno-sanitize-recover=all',
             *flags,'test.cpp','-o',exe],cwd=tmp,check=True)
    for name in ['first','second']:
        src=member('ternary/'+name+'.cpp')
        for even in [False,True]:
            build(src,even)
            for w in WEIGHTS:
                if w>13 or (w%2==0)!=even: continue
                result=check_output([exe,str(w)],cwd=tmp,text=True,timeout=600)
                assert result==record(name,w),(name,w)
                print(name,w,'full replay agrees')
            if not even:
                assert hitset(check_output([exe,'4'],cwd=tmp,text=True))=={((0,1),(0,1))}
                p=run([exe,'8'],cwd=tmp,text=True,stdout=PIPE,stderr=PIPE,timeout=60)
                expected='continuous family' if name=='first' else 'nonrigid solution'
                assert p.returncode and expected in p.stderr,(p.returncode,p.stderr)
                print(name,'unfiltered 4 aligned, 8 family guard')
            build(filtered(src,name),even)
            w=16 if even else 17
            log=record(name,w)
            hits=hitset(log)
            out=check_output([exe,str(w)],cwd=tmp,text=True,input=prefixes(hits),timeout=600)
            assert hitset(out)==hits
            stats=out.splitlines()[-2].split()
            assert stats[-1]==log.splitlines()[-2].split()[-1]
            print(name,w,'filtered',len(hits),'supports',stats[-1],'successful visits,',stats[-3],'calls')
        if name=='second':
            changed=edit(src,'hash[i]=z;','hash[i]=0;')
            changed=edit(changed,'if(f.size>1 && t.repeated())return;','')
            build(changed,False)
            test=check_output([exe,'13'],cwd=tmp,text=True,timeout=600)
            assert hitset(test)==hitset(record(name,13))
            print('Forced identical hashes, cache disabled, 13 supports agree')

if __name__=='__main__':
    with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        main(Path(tmp))
    print('All replay checks passed.')
