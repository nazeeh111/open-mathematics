"""Check the paper index, single-source archives and four example drawings."""
from pathlib import Path
import re
import tarfile

from least_figure import drawing as least_wheel
from marked_figure import draw as draw_marked
from packet_figure import draw
from pinwheel_figure import drawing
from verify_61 import check


def collection():
    here = Path(__file__).resolve().parent
    source = (here/"PAPERS.md").read_text(encoding="utf-8")
    rows = [line for line in source.splitlines() if line.startswith("| [")]
    seen = set()
    for row in rows:
        links = re.findall(r"\]\(([^)]+)\)",row)
        if len(links)!=3:
            raise ValueError(row)
        stem = Path(links[0]).stem
        if stem in seen or links!=[stem+tail for tail in (".pdf",".tex","-arxiv.tar.gz")]:
            raise ValueError(row)
        pdf,tex,archive = (here/f for f in links)
        with pdf.open("rb") as inp:
            if inp.read(5)!=b"%PDF-":
                raise ValueError(pdf.name)
        with tarfile.open(archive,"r:gz") as pack:
            if pack.getnames()!=[tex.name] or not pack.getmember(tex.name).isfile():
                raise ValueError(archive.name)
            if pack.extractfile(tex.name).read()!=tex.read_bytes():
                raise ValueError("different sources: "+stem)
        seen.add(stem)
    if not seen:
        raise ValueError("empty paper index")
    for suffix in (".pdf",".tex","-arxiv.tar.gz"):
        actual = {p.name[:-len(suffix)] for p in here.glob("*"+suffix)}
        if actual!=seen:
            raise ValueError((suffix,sorted(actual^seen)))
    check((here/"packet-example.svg").read_bytes()==draw().encode())
    check((here/"pinwheel.svg").read_bytes()==drawing().encode("utf-8"))
    check((here/"marked-example.svg").read_bytes()==draw_marked().encode("utf-8"))
    check((here/"least-wheel.svg").read_bytes()==least_wheel().encode("utf-8"))
    return len(seen)


if __name__=="__main__":
    count = collection()
    print(count,"papers | all PDF and TeX links present | all single-source archives match")
    print("The marked-line, packet, pinwheel and least-waste illustrations match.")
