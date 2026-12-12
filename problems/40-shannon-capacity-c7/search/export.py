"""Convert an explicit certificate to the search engine's line format."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import SEED, read, ten_words


def write_book(out, doc, key):
    books, factors = doc['books'], doc['factors']
    for f in SEED[1:4]:
        print(len(f), *f, file=out)
    print(len(factors), file=out)
    for f in factors:
        print(len(f), *f, file=out)
    r = books[key]
    print(len(r), len(r[0]), file=out)
    for w in r:
        print(*w, file=out)


if __name__ == '__main__':
    out = Path(sys.argv[2])
    out.mkdir(exist_ok=True, parents=True)
    doc = read(sys.argv[1])
    for k in doc['books']:
        with (out / (k+'.txt')).open('w') as f:
            write_book(f, doc, k)
    with (out / 'ten.txt').open('w') as f:
        for region in SEED[1:4]:
            print(len(region), *region, file=f)
        for x, y in sorted(ten_words()):
            print(x, y, file=f)
