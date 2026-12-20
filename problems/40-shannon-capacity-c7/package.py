#!/usr/bin/env python3
"""Package a self-contained manuscript and build the PDF in a clean directory."""
from hashlib import sha256
from pathlib import Path
from io import BytesIO
import gzip
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent


def entries(which):
    target = ROOT/which
    if which == 'paper':
        subprocess.run([sys.executable,'-IB','tables.py'], cwd=target, check=True)
        yield 'numbers.tex',(target/'numbers.tex').read_bytes()
        yield 'templates.tex',(target/'templates.tex').read_bytes()
        for name in ('cover.tex','refinement.tex'):
            yield name,(target/name).read_bytes()
        yield 'rounding.tex',(target/'rounding.tex').read_bytes()
        for src in ['rounding.cpp','audit/orbit.cpp','audit/fixed.py']:
            yield 'anc/'+src,(ROOT/src).read_bytes()
        for name in ['verify.py','check.py','preceding.py','bounds.py','encode.py','residual.py',
                     'renewal.py','finite.py','interior.py','forest.py',
                     'audit/cliques.py','audit/catalogue.py','audit/prices.py',
                     'audit/recurrence.py','audit/menus.py','audit/split.py','search/templates.py','search/pool.json','audit/cubes.py','audit/allpairs.c']:
            data=(ROOT/name).read_bytes()
            # Ancillary files are plain text, without a second compression layer.
            for stem in (b'code',b'rectangles',b'example',b'earlier',b'placement',b'initial39'):
                data=data.replace(stem+b'.json.gz',stem+b'.json')
            yield 'anc/'+name,data
        for name in ['verified.json','templates.json','direct.json','finite.json','extended.json',
                     'interior.json','forest.json','split.json','catalogue.json','cover.json','prices.json',
                     'truth.json','wright.json','comparison.json','first.json','preceding.json','earlier.json.gz','placement.json.gz','initial39.json.gz','du.json','reported-kawane.json','replays.json','bpz_seed.json',
                     'rules.json','exchanges.txt','Ahmed-MIT.txt','code.json.gz','rectangles.json.gz',
                     'example.json.gz']:
            data=(ROOT/'data'/name).read_bytes()
            if name.endswith('.gz'):
                data=gzip.decompress(data)
                name=name[:-3]
            yield 'anc/data/'+name,data
        with zipfile.ZipFile(ROOT/'data/notices.zip') as notices:
            for name in notices.namelist():
                if not name.endswith('/'):
                    yield 'anc/data/notices/'+name,notices.read(name)
        notice=(ROOT/'NOTICE.md').read_text().replace('data/notices.zip','data/notices/')
        yield 'anc/NOTICE.md',notice.encode()
        yield 'anc/README.txt',(
            "The code and layout are supplied here as plain JSON. The filename references\n"
            "in the scripts have been adjusted from the compressed repository copies.\n"
            "All Python verification uses the standard library, version 3.11 or later.\n\n"
            "python3 -B verify.py\n"
            "python3 -B renewal.py\n"
            "python3 -B interior.py\n"
            "python3 -B forest.py\n"
            "python3 -B finite.py\n"
            "python3 -IB audit/cliques.py\n"
            "python3 -IB audit/catalogue.py\n"
            "python3 -IB audit/prices.py\n"
            "python3 -IB audit/recurrence.py\n"
            "python3 -IB audit/menus.py\n"
            "python3 -IB audit/split.py\n"
            "python3 -B search/templates.py proof-search\n"
            "python3 -B check.py\n"
            "python3 -B preceding.py\n"
            "python3 -B residual.py\n"
            "python3 -B bounds.py\n"
            "python3 -B encode.py 0 1\n"
            "python3 -B encode.py --short 0 1\n"
            "python3 -B encode.py --blocks 140 0 1\n"
            "python3 -B encode.py --finite 8400 0 1\n"
            "python3 -B encode.py --interior 140 0 1\n"
            "python3 -B encode.py --forest 140 0 1\n"
            "python3 -B encode.py --split 8400 0 1\n"
            "cc -O3 -std=c11 audit/allpairs.c -o allpairs\n"
            "python3 -IB audit/cubes.py ./allpairs\n\n"
            "For the separate result on the circular orbit use a C++20 compiler.\n"
            "c++ -std=c++20 -O3 rounding.cpp -o rounding\n"
            "./rounding\n\n"
            "The independent check below handles all 382^4 phase choices after\n"
            "normalizing the first coordinate. It takes longer than the primary check.\n"
            "c++ -std=c++20 -O3 audit/orbit.cpp -o orbit\n"
            "./orbit\n"
            "python3 -IB audit/fixed.py\n\n"
            "See NOTICE.md and data/notices for provenance, credits and licenses.\n").encode()
    if which == 'marks':
        for name in ['geometry.tex','counting.tex','trees.tex','verification.tex','stationary.tex','references.tex']:
            yield name,(target/name).read_bytes()
        for name in ['check.py','program.py','raw.py','geometry.py','weights.py','grid.py',
                     'backwards.py','groups.py','flow.py','integral.py','allocation.json','result.json','comparisons.json']:
            yield 'anc/marks/'+name,(target/name).read_bytes().replace(
                b'ingredients.json.gz',b'ingredients.json')
        yield 'anc/marks/ingredients.json',gzip.decompress((target/'ingredients.json.gz').read_bytes())
        for name in ['verify.py','data/bpz_seed.json','data/rules.json','data/exchanges.txt',
                     'audit/conditional.c','audit/marked.py','audit/panels.py','audit/stationary.py','audit/allpairs.c']:
            yield 'anc/'+name,(ROOT/name).read_bytes().replace(b'ingredients.json.gz',b'ingredients.json')
        helpers=(ROOT/'audit/cubes.py').read_text().split('def side_books(')[0]
        yield 'anc/audit/cubes.py',helpers.encode()
        with zipfile.ZipFile(ROOT/'data/notices.zip') as notices:
            for name in notices.namelist():
                if not name.endswith('/'):
                    yield 'anc/data/notices/'+name,notices.read(name)
        yield 'anc/NOTICE.md',(target/'NOTICE.md').read_bytes()
        yield 'anc/README.txt',(
            "Run these commands in the ancillary directory with Python 3.11 or later.\n"
            "Only the Python standard library and a C11 compiler are needed.\n\n"
            "python3 -B marks/check.py\n"
            "python3 -B marks/flow.py\n"
            "python3 -B marks/integral.py\n"
            "cc -O3 -std=c11 audit/allpairs.c -o allpairs\n"
            "cc -O3 -std=c11 audit/conditional.c -o conditional\n"
            "python3 -IB audit/marked.py ./allpairs ./conditional\n\n"
            "The second check uses the shared cube routines through ten_volume.\n"
            "All mathematical data are included as text. See NOTICE.md for provenance.\n").encode()
    if which == 'matching':
        for name in ['geometry.tex','construction.tex','count.tex','arrays.tex',
                     'integer.tex','reassign.tex','quartets.tex','refinement.tex','coupled.tex','partition.tex','recombined.tex','biased.tex','profiles.tex','mixture.tex','phasecost.tex','references.tex']:
            yield name,(target/name).read_bytes()
        for name in ['check.py','plan.json','totals.json','slots.py','slots.json',
                     'slots-plan.json','slots-totals.json','labels.py',
                     'labels-plan.json','labels-totals.json','bilateral.py','trees.py',
                     'both-plan.json','both-totals.json','tuned-plan.json','tuned-totals.json',
                     'select-plan.json','select-totals.json','inner-plan.json','inner-totals.json',
                     'quartets-plan.json','quartets-totals.json','ports-plan.json',
                     'ports-totals.json','prices-plan.json','prices-totals.json',
                     'branches-plan.json','branches-totals.json','shapes-plan.json',
                     'shapes-totals.json','products-plan.json','products-totals.json',
                     'leafdag.py','paired-plan.json','paired-totals.json',
                     'rebalance-plan.json','rebalance-totals.json',
                     'revised-plan.json','revised-totals.json',
                     'offers-plan.json','offers-totals.json',
                     'partition.py','partition-plan.json','partition-cuts.json','partition-totals.json',
                     'consolidated-plan.json','consolidated-cuts.json','consolidated-totals.json',
                     'refit-plan.json','refit-cuts.json','refit-totals.json',
                     'reroute-plan.json','reroute-cuts.json','reroute-totals.json',
                     'refined-plan.json','refined-cuts.json','refined-totals.json',
                     'shared-plan.json','shared-cuts.json','shared-totals.json',
                     'phased-plan.json','phased-cuts.json','phased-totals.json',
                     'augmented-plan.json','augmented-cuts.json','augmented-totals.json',
                     'recombined-plan.json','recombined-cuts.json','recombined-totals.json',
                     'biased-plan.json','biased-cuts.json','biased-totals.json',
                     'mixture-plan.json','mixture-cuts.json','mixture-totals.json']:
            yield 'anc/matching/'+name,(target/name).read_bytes()
        for name in ['program.py','raw.py','geometry.py','weights.py','groups.py',
                     'flow.py','grid.py','backwards.py','comparisons.json','NOTICE.md']:
            yield 'anc/marks/'+name,(ROOT/'marks'/name).read_bytes().replace(
                b'ingredients.json.gz',b'ingredients.json')
        yield 'anc/marks/ingredients.json',gzip.decompress(
            (ROOT/'marks/ingredients.json.gz').read_bytes())
        for name in ['verify.py','data/bpz_seed.json','data/rules.json','data/exchanges.txt',
                     'audit/conditional.c','audit/marked.py','audit/stationary.py',
                     'audit/matching.py','audit/slots.py','audit/labels.py','audit/expanded.py',
                     'audit/bilateral.py','audit/bilateral.c','audit/spread.py','audit/examples.py',
                     'audit/tree_test.py','audit/quartets.py','data/liu.json',
                     'audit/december.py','audit/december.json','audit/du.py',
                     'audit/reconstruct.py','audit/signed.py','audit/branches.py',
                     'audit/couplings.py','audit/paired.py','audit/paired_examples.py',
                     'audit/reassignments.py','audit/group_order.py',
                     'audit/partition.py','audit/multiplicity.py','data/earlier-powers.json',
                     'audit/phase_examples.py','audit/pulikkoonattu.py','audit/product_examples.py',
                     'audit/table_examples.py','audit/phase_cost.py','audit/four_phases.py',
                     'fetch.py','sources.json',
                     'audit/allpairs.c']:
            body=(ROOT/name).read_bytes()
            if name not in ('audit/expanded.py','audit/spread.py','audit/couplings.py','audit/paired.py','audit/multiplicity.py'):
                body=body.replace(b'ingredients.json.gz',b'ingredients.json')
            yield 'anc/'+name,body
        helpers=(ROOT/'audit/cubes.py').read_text().split('def side_books(')[0]
        yield 'anc/audit/cubes.py',helpers.encode()
        with zipfile.ZipFile(ROOT/'data/notices.zip') as notices:
            for name in notices.namelist():
                if not name.endswith('/'):
                    yield 'anc/data/notices/'+name,notices.read(name)
        yield 'anc/matching/NOTICE.md',(target/'NOTICE.md').read_bytes()
        yield 'anc/README.txt',(
            "The local tests use Python 3.11 or later. Some older tests need a C11 compiler.\n"
            "Run the following commands in this directory.\n\n"
            "For the strongest bound in Theorem 15.1 use the first three commands.\n"
            "python3 -IB matching/partition.py --mixture --derive\n"
            "python3 -IB audit/multiplicity.py --mixture\n"
            "python3 -IB audit/partition.py --mixture\n\n"
            "The direct enumeration accepts --checkpoint mixture.state to resume.\n"
            "To compare retained tables, append --rows A.json to the second command\n"
            "and --rows B.json to the third command, with two unused file names.\n"
            "Run an independent reconstruction from the physical inputs with\n"
            "python3 -IB audit/four_phases.py\n"
            "Append --rows A.json to compare an existing file from the second command.\n"
            "For the shared choice bounds in Section 16 run\n"
            "python3 -IB audit/phase_cost.py\n\n"
            "For Theorem 13.1 with two phases use the next three commands.\n"
            "python3 -IB matching/partition.py --biased --derive\n"
            "python3 -IB audit/multiplicity.py --biased\n"
            "python3 -IB audit/partition.py --biased\n\n"
            "The last command accepts --checkpoint biased.state to resume a local run.\n"
            "For small checks of phases, table support and prices in Sections 13 and 14 use\n"
            "python3 -IB audit/table_examples.py\n\n"
            "For the recombined products of Theorem 12.1 use the next three commands.\n"
            "python3 -IB matching/partition.py --recombined --derive\n"
            "python3 -IB audit/partition.py --recombined\n"
            "python3 -IB audit/multiplicity.py --recombined\n\n"
            "For the other bound in Theorem 12.1 run the same checks with --augmented.\n"
            "python3 -IB matching/partition.py --augmented --derive\n"
            "python3 -IB audit/partition.py --augmented\n"
            "python3 -IB audit/multiplicity.py --augmented\n\n"
            "For the optional external comparisons in Section 12, use Python 3.11 or later,\n"
            "a C11 compiler and the four pinned JSON inputs. Only --fetch needs a network.\n"
            "python3 -IB audit/pulikkoonattu.py rp-data --fetch\n\n"
            "For checks of explicit products and continuations run these commands.\n"
            "python3 -IB audit/product_examples.py\n"
            "python3 -IB audit/phase_examples.py\n\n"
            "For Theorem 11.7 (one bit per copy) run the next three commands.\n"
            "python3 -IB matching/partition.py --phased --derive\n"
            "python3 -IB audit/partition.py --phased\n"
            "python3 -IB audit/multiplicity.py --phased\n\n"
            "For the common policy changes of Theorem 11.6, use these commands.\n"
            "python3 -IB matching/partition.py --shared --derive\n"
            "python3 -IB audit/partition.py --shared\n"
            "python3 -IB audit/multiplicity.py --shared\n\n"
            "For the preceding 44-pool plan of Theorem 11.5, use these commands.\n"
            "python3 -IB matching/partition.py --refined --derive\n"
            "python3 -IB audit/partition.py --refined\n"
            "python3 -IB audit/multiplicity.py --refined\n\n"
            "For the two 35-pool plans in Theorem 11.4, use these commands.\n"
            "python3 -IB matching/partition.py --reroute --derive\n"
            "python3 -IB audit/partition.py --reroute\n"
            "python3 -IB audit/multiplicity.py --reroute\n\n"
            "python3 -IB matching/partition.py --refit --derive\n"
            "python3 -IB audit/partition.py --refit\n"
            "python3 -IB audit/multiplicity.py --refit\n\n"
            "The three checks of Theorem 11.3 (35 pools) are independent of earlier runs.\n"
            "python3 -IB matching/partition.py --consolidated --derive\n"
            "python3 -IB audit/partition.py --consolidated\n"
            "python3 -IB audit/multiplicity.py --consolidated\n\n"
            "For Theorem 11.1 (38 pools) use the following commands.\n"
            "python3 -IB matching/partition.py --derive\n"
            "python3 -IB audit/partition.py\n"
            "python3 -IB audit/multiplicity.py\n\n"
            "The following commands reproduce the earlier constructions.\n"
            "python3 -B matching/bilateral.py\n"
            "cc -O3 -std=c11 audit/allpairs.c -o allpairs\n"
            "cc -O3 -std=c11 audit/bilateral.c -o bilateral\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral\n"
            "python3 -IB audit/spread.py\n\n"
            "For the second certificate run these additional commands.\n"
            "python3 -B matching/bilateral.py --tuned\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/tuned-plan.json matching/tuned-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/tuned-plan.json --claim matching/tuned-totals.json\n\n"
            "Run the following commands for the two further certificates.\n"
            "python3 -B matching/bilateral.py --select\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/select-plan.json matching/select-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/select-plan.json --claim matching/select-totals.json\n\n"
            "python3 -B matching/bilateral.py --inner\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/inner-plan.json matching/inner-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/inner-plan.json --claim matching/inner-totals.json\n\n"
            "Run these commands for the three certificates in Section 8.\n"
            "python3 -B matching/bilateral.py --quartets\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/quartets-plan.json matching/quartets-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/quartets-plan.json --claim matching/quartets-totals.json\n\n"
            "python3 -B matching/bilateral.py --ports\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/ports-plan.json matching/ports-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/ports-plan.json --claim matching/ports-totals.json\n\n"
            "python3 -B matching/bilateral.py --prices\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/prices-plan.json matching/prices-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/prices-plan.json --claim matching/prices-totals.json\n\n"
            "Run these commands for the three certificates in Section 9.\n"
            "python3 -B matching/bilateral.py --branches\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/branches-plan.json matching/branches-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/branches-plan.json --claim matching/branches-totals.json\n\n"
            "python3 -B matching/bilateral.py --shapes\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/shapes-plan.json matching/shapes-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/shapes-plan.json --claim matching/shapes-totals.json\n\n"
            "python3 -B matching/bilateral.py --products\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/products-plan.json matching/products-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/products-plan.json --claim matching/products-totals.json\n\n"
            "python3 -B matching/bilateral.py --paired\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/paired-plan.json matching/paired-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/paired-plan.json --claim matching/paired-totals.json\n\n"
            "python3 -B matching/bilateral.py --rebalance\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/rebalance-plan.json matching/rebalance-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/rebalance-plan.json --claim matching/rebalance-totals.json\n\n"
            "python3 -B matching/bilateral.py --revised\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/revised-plan.json matching/revised-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/revised-plan.json --claim matching/revised-totals.json\n\n"
            "python3 -B matching/bilateral.py --offers\n"
            "python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/offers-plan.json matching/offers-totals.json\n"
            "python3 -IB audit/spread.py --plan matching/offers-plan.json --claim matching/offers-totals.json\n\n"
            "Additional tests of the geometry, tree optimization and failure cases follow.\n"
            "python3 -IB audit/quartets.py\n"
            "python3 -IB audit/examples.py\n"
            "python3 -IB audit/tree_test.py\n"
            "python3 -IB audit/reconstruct.py\n"
            "python3 -IB audit/branches.py\n"
            "python3 -IB audit/couplings.py\n"
            "python3 -IB audit/paired_examples.py\n"
            "python3 -IB audit/reassignments.py\n"
            "python3 -IB audit/group_order.py\n\n"
            "Fetching data for the comparisons in Section 15 requires Git and internet access.\n"
            "The pinned inputs for the three external comparisons are downloaded separately.\n"
            "Omit --fetch on later runs. No external verifier is executed.\n"
            "python3 -IB audit/december.py competitors --fetch\n\n"
            "See matching/NOTICE.md, marks/NOTICE.md and data/notices for sources.\n").encode()
    if which == 'frames':
        subprocess.run([sys.executable,'-IB','table.py'],cwd=target,check=True)
        yield 'core.tex',(target/'core.tex').read_bytes()
        for name in ('check.py','certificate.json','table.py','audit.cpp','outside.py','outside.json','strips.py'):
            yield 'anc/frames/'+name,(target/name).read_bytes()
        yield 'anc/README.md',(target/'README.md').read_bytes()
        yield 'anc/data/bpz_seed.json',(ROOT/'data/bpz_seed.json').read_bytes()
        with zipfile.ZipFile(ROOT/'data/notices.zip') as notices:
            for name in ('bpz/LICENSE','bpz/source-header.txt','lvfa/licenses/APACHE-2.0.txt'):
                yield 'anc/data/notices/'+name,notices.read(name)
    if which in ('energy','pencils'):
        yield 'anc/check.py',(target/'check.py').read_bytes()
    if which == 'symmetry':
        for name in ('check.py','audit.cpp'):
            yield 'anc/'+name,(target/name).read_bytes()
    if which == 'windows':
        yield 'anc/check.py',(target/'check.py').read_bytes()
    if which == 'rigidity':
        yield 'anc/cover.py',(target/'cover.py').read_bytes()
    if which == 'inertia':
        yield 'types.tex',(target/'types.tex').read_bytes()
        yield 'anc/weights.json',(target/'weights.json').read_bytes()
        for name in ('certificate.py','audit.py'):
            yield 'anc/'+name,(target/name).read_bytes()
        yield 'anc/README.txt',(
            "Run from the extracted source directory with Python 3.11 or newer.\n"
            "The second command computes the weights from the printed types.\n\n"
            "python3 -IB anc/certificate.py\n"
            "python3 -IB anc/certificate.py --solve\n"
            "python3 -IB anc/audit.py\n").encode()
    yield 'main.tex',(target/'main.tex').read_bytes()


def release(which):
    if which not in ('pencils','energy','matching','marks','symmetry','windows','frames','paper','trace-bound','inertia','tensor','rigidity','autocorrelation'):
        raise ValueError('choose pencils, energy, matching, marks, symmetry, windows, frames, paper, trace-bound, inertia, tensor, rigidity or autocorrelation')
    out = ROOT/which
    work = ROOT/'.work'
    work.mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix=which+'-',dir=work))
    print('Clean build directory',build,flush=True)
    archive = build/'arxiv.tar.gz'
    expected = dict(entries(which))
    with archive.open('wb') as stream, gzip.GzipFile(filename='',mode='wb',fileobj=stream,mtime=0) as gz:
        with tarfile.open(fileobj=gz,mode='w',format=tarfile.USTAR_FORMAT) as tf:
            for name,data in sorted(expected.items()):
                item=tarfile.TarInfo(name)
                item.size=len(data)
                tf.addfile(item,BytesIO(data))
    source = build/'unpacked'
    source.mkdir()
    with tarfile.open(archive,'r:gz') as tf:
        if sorted(expected)!=tf.getnames():
            raise ValueError("archive index differs")
        for info in tf:
            if not info.isfile() or Path(info.name).is_absolute() or '..' in Path(info.name).parts:
                raise ValueError(info.name)
            dest=source/info.name
            dest.parent.mkdir(exist_ok=True,parents=True)
            data=tf.extractfile(info).read()
            if data!=expected[info.name]:
                raise ValueError("archive changed "+info.name)
            dest.write_bytes(data)
    cache=build/'texmf'
    cache.mkdir()
    env=dict(os.environ,TEXMFVAR=str(cache),TEXMFCONFIG=str(cache),
             SOURCE_DATE_EPOCH='1797033600',FORCE_SOURCE_DATE='1',TZ='UTC')
    for n in range(1,4):
        with (build/f'run{n}.txt').open('wb') as log:
            subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error',
                            '-interaction=nonstopmode','main.tex'],cwd=source,env=env,stdout=log,check=True)
    issues=re.findall(r'^.*(?:Overfull|Underfull|Warning|undefined).*$',
                      (source/'main.log').read_text(errors='replace'),re.MULTILINE)
    if issues:
        raise ValueError('\n'.join(issues))
    pdf=source/'main.pdf'
    if (source/'main.tex').read_bytes()!=(out/'main.tex').read_bytes():
        raise ValueError('source changed while building')
    print('Pages',re.search(r'Output written on main.pdf \((\d+) pages',
                              (source/'main.log').read_text(errors='replace'))[1])
    for p in (pdf,archive):
        data=p.read_bytes()
        (out/p.name).write_bytes(data)
        print(sha256(data).hexdigest(),p.name)
    (work/(which+'-latest.txt')).write_text(str(build)+'\n')


if __name__=='__main__':
    for arg in sys.argv[1:]:
        release(arg)
