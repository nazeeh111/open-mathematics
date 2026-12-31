"""Cross-check the offline and optional portfolio demonstration with Node.js.

Use only on a trusted checkout. This executes the example's own JavaScript.
Python independently evaluates determinants and ratios for the same settings.
"""
import argparse
from itertools import permutations,combinations,product
from math import prod,isqrt
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent


def require(ok,why):
    if not ok:
        raise ValueError(why)


def det(rows):
    out = 0
    for p in permutations(range(len(rows))):
        inv = sum(a>b for j,b in enumerate(p) for a in p[:j])
        out += (-1)**inv*prod(r[j] for r,j in zip(rows,p,strict=True))
    return out


def exact(values,fixed,e):
    scaled = {b:v*4**(16+sum(e[t] for t in b)) for b,v in values.items()}
    total = sum(scaled.values())
    scores = [35*scaled[b] for b in fixed]
    best = min(range(7),key=scores.__getitem__)
    require(scores[best]*1000000<6889*total,"certificate violated")
    result = []
    for s in scores:
        z = isqrt(s*10**12//total)
        z += int(z*z*total<s*10**12)
        result.append(f"{z//10**6}.{z%10**6:06d}")
    return {"winner":best,"ratios":result}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--site",type=Path,help="optional path to the reader's directory")
    args = ap.parse_args()
    src = (HERE/"gains.html").read_text()
    scripts = re.findall(r"<script>\n(.*?)  </script>",src,flags=re.S)
    require(len(scripts)==1 and 'src=' not in src,"standalone script")
    js = scripts[0]
    if args.site:
        require((args.site/"gain-list.js").read_text()==js,"portfolio script")
        require((args.site/"gain-list.css").read_text() in src,"portfolio style")
        host = (args.site/"index.html").read_text()
        panel = src[src.index('<div id="gain-panel"'):src.index('</details>')]
        require(panel in host and 'src="gain-list.js" defer' in host,"portfolio controls")
    rows = json.loads((HERE.parent/"orbits/unit/random-4.json").read_text())["rows"]
    rec = json.loads((HERE.parent/"dispersion/records/random-4-fitted.json").read_text())
    contacts = rec["contacts"]
    fixed = [tuple(c["block"]) for c in contacts]
    w = contacts[0]["weights"]
    require(all(c["weights"]==w for c in contacts),"single field")
    require(json.loads(re.search(r"const rows = (.*);",js)[1])==rows,"directions")
    require(json.loads(re.search(r"const reference = (.*)\.map\(BigInt\);",js)[1])
            ==list(map(str,w)),"trial weights")
    require(json.loads(re.search(r"const listed = (.*);",js)[1])==
            ["".join(str(i+1) for i in b) for b in fixed],"trial blocks")
    for j,b in enumerate(fixed):
        require(f'id="gain-block-{j}"><th scope="row">'+" ".join(str(i+1) for i in b)
                +"</th>" in src,"displayed labels")
    values = {b:det([rows[i] for i in b])**2*prod(w[i] for i in b)
              for b in combinations(range(7),4)}
    examples = list(product((-4,0,4),repeat=7))
    examples += [(1,0,0,0,0,0,0),(2,0,0,2,2,2,0)]
    examples += [tuple(x if i==j else 0 for i in range(7))
                 for j in range(7) for x in (-3,-2,-1,1,2,3)]
    cases = sorted(set(examples))
    program = js + '\nconst tests = JSON.parse(require("node:fs").readFileSync(0,"utf8"));'
    program += '\nconsole.log(JSON.stringify(tests.map(module.exports)));'
    result = json.loads(subprocess.check_output(["node","-e",program],
                        input=json.dumps(cases),text=True))
    for e,item in zip(cases,result,strict=True):
        require(item==exact(values,fixed,e),f"setting {e}")
    demo = exact(values,fixed,(1,0,0,0,0,0,0))
    require(fixed[demo["winner"]]==(2,3,4,5) and demo["ratios"][demo["winner"]]=="0.044215",
            "starting setting")
    print("Verified",len(cases),"gain settings,",7*len(cases),
          "outward-rounded ratios and every selected block.")


if __name__=="__main__":
    main()
