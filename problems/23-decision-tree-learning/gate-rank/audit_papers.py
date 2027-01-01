"""Check final archives, PDF metadata, embedded fonts and link targets (pypdf)."""
from hashlib import sha256
from pathlib import Path
import re
import tarfile
from urllib.parse import urlsplit

from pypdf import PdfReader


HERE = Path(__file__).resolve().parent


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def normalize(s):
    return re.sub(r'[^a-z]', '', s.casefold())


def audit(name):
    src = HERE / (name + '.tex')
    pdf = HERE / (name + '.pdf')
    bundle = HERE / (name + '.tar.gz')
    with tarfile.open(bundle) as archive:
        require(archive.getnames() == [src.name] and archive.getmembers()[0].isreg(), name)
        require(archive.extractfile(src.name).read() == src.read_bytes(), 'source mismatch')
    tex = src.read_text(encoding='utf-8')
    items = re.split(r'\\bibitem\{([^}]+)\}', tex)
    keys = items[1::2]
    cited = {x.strip() for group in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}', tex)
             for x in group.split(',')}
    require(set(keys) == cited and len(keys) == len(cited), 'citation mismatch ' + name)
    expected = set()
    for key, part in zip(keys, items[2::2]):
        targets = set(re.findall(r'\\href\{(https:[^{}]+)\}', part))
        targets.update('https://arxiv.org/abs/'+v for v in re.findall(r'\\ax\{([^}]+)\}', part))
        targets.update('https://doi.org/'+v for v in re.findall(r'\\doi\{([^}]+)\}', part))
        require(len(targets) == 1, 'bibliography entry ' + key)
        expected.update(targets)
    reader = PdfReader(pdf, strict=True)
    meta = reader.metadata
    first = normalize(reader.pages[0].extract_text())
    for item in (meta.title, meta.author, 'abstract'):
        require(item and normalize(item) in first, 'front matter ' + name)
    names = set(reader.named_destinations)
    outside, fonts = set(), set()
    internal = 0
    for number, page in enumerate(reader.pages, 1):
        text = page.extract_text()
        require(len(text) > 160 and '??' not in text, (name, number))
        require(all(x not in text for x in ('file:///', '/Users/', 'localhost')), (name, number))
        for ref in page.get('/Annots', []):
            info = ref.get_object()
            if '/A' not in info:
                continue
            action = info['/A']
            if '/URI' in action:
                url = action['/URI']
                require(urlsplit(url).scheme == 'https' and not any(c.isspace() for c in url), url)
                outside.add(url)
            elif '/D' in action:
                require(action['/D'] in names, action['/D'])
                internal += 1
        for _, ref in page['/Resources']['/Font'].items():
            font = ref.get_object()
            fonts.add(font['/BaseFont'])
            require(font['/Subtype'] != '/Type3', (number, font['/BaseFont']))
            require(any(f in font['/FontDescriptor'] for f in ('/FontFile', '/FontFile2', '/FontFile3')),
                    (number, font['/BaseFont']))
    require(outside == expected and len(outside) == len(cited), 'URL mismatch ' + name)
    print(name, len(reader.pages), 'pages,', len(fonts), 'fonts,', internal, 'internal links,',
          len(outside), 'references')
    for p in (src, bundle, pdf):
        print(sha256(p.read_bytes()).hexdigest(), p.name, flush=True)


if __name__ == '__main__':
    for stem in ('profiles', 'monotone', 'greedy', 'restrictions', 'faces', 'certificates', 'incidence',
                 'symmetries', 'subsets', 'sections', 'histories', 'selectors', 'integrity', 'interleaving',
                 'lookahead', 'matroid', 'orientations', 'pivots', 'markers', 'transcripts', 'guards', 'paired', 'bounded',
                 'frequency'):
        audit(stem)
