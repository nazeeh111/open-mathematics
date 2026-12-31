"""Generate the study's 47-block figure from a checked integer certificate."""
from math import comb
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent/"dispersion"
sys.path.insert(0,str(DATA))
from verify import need,verify


def svg():
    matrix = json.loads((DATA/"large/mod-24.json").read_text())
    proof = json.loads((DATA/"large/list-24.json").read_text())
    result = verify(matrix,proof)
    blocks = [r["block"] for r in proof["contacts"]]
    n,m = len(matrix["rows"]),len(matrix["rows"][0])
    need(n==47 and m==24 and result["distinct"]==len(blocks)==n,"47 by 24")
    need(result["balanced"] and result["saving"]>24,"volume threshold")
    mask = "\n".join(
        '      <path d="' + "".join(f"M{9*j} {8*i}h8v7h-8Z" for j in b)+'"/>'
        for i,b in enumerate(blocks))
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="528"
  viewBox="0 0 1040 528" role="img" aria-labelledby="title description">
  <title id="title">A list that works for every positive gain setting</title>
  <desc id="description">The 47 rows show which 24 sensors form each block.
  At every positive gain setting, at least one listed volume lies below
  one part in 4096 of the root mean square for this modular array.</desc>
  <rect width="1040" height="528" fill="#f5f8f8"/>
  <g font-family="Helvetica,Arial,sans-serif" fill="#102d40">
    <text x="44" y="47" font-size="23" font-weight="bold">47 blocks of 24 sensors</text>
    <g font-size="16" fill="#435d6a" text-anchor="middle">
      <text x="48" y="85">1</text>
      <text x="147" y="85">12</text>
      <text x="255" y="85">24</text>
      <text x="363" y="85">36</text>
      <text x="462" y="85">47</text>
    </g>
    <rect x="44" y="99" width="422" height="375" fill="#dbe6e7"/>
    <g transform="translate(44 99)" fill="#006963">
{mask}
    </g>
    <rect x="44" y="494" width="12" height="12" fill="#006963"/>
    <text x="66" y="505" font-size="17" fill="#354f60">A filled cell selects the sensor in that column.</text>
    <path d="M507 34V498" stroke="#bbced0"/>
    <text x="551" y="65" font-size="17" font-weight="bold" letter-spacing="2" fill="#006963">ONE CERTIFIED EXAMPLE</text>
    <text x="549" y="126" font-size="41" font-weight="bold">{comb(n,m):,}</text>
    <text x="551" y="160" font-size="22" fill="#354f60">possible blocks in 24 dimensions</text>
    <path d="M551 192H994" stroke="#bbced0"/>
    <text x="551" y="236" font-size="22">Choose any positive sensor gains.</text>
    <text x="551" y="269" font-size="22">One listed block has volume below</text>
    <text x="545" y="359" fill="#006963" font-weight="bold" font-size="86">1 / 4096</text>
    <text x="551" y="402" font-size="22">of the root mean square volume</text>
    <text x="551" y="434" font-size="22">over all blocks at those gains.</text>
    <text x="551" y="491" font-size="18" fill="#435d6a">The block can change with the gains.</text>
  </g>
</svg>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    opt = parser.parse_args()
    data = svg()
    if opt.check:
        need(data==(HERE/"blocks.svg").read_text(),"selection chart")
        print("47 by 47 selection grid and strict volume threshold verified.")
    else:
        sys.stdout.write(data)


if __name__=="__main__":
    main()
