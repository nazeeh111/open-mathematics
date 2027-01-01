"""Draw the two fixed blocks and the distinguishability test from the records."""
import argparse
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent/"pairs"
sys.path.insert(0,str(DATA))
from certificate import need,verify
from signals import check


def read(path):
    return json.loads(path.read_text())


def svg():
    a = read(DATA.parent/"dispersion/large/mod-24.json")
    n,m = len(a["rows"]),len(a["rows"][0])
    v = read(DATA/"records/mod-24-23-volume.json")
    g = read(DATA/"records/mod-24-1-omega.json")
    selection = verify(a,v)
    exchange = verify(a,g)
    val,labels = check(a,{},read(DATA/"witness/mod-24-1-omega.json"))
    need((n,m)==(47,24) and v["shared"]==23 and selection["volume4"]*79000**4<1,
         "relative volume and shared label")
    need(g["shared"]==1 and g["exchange"]==[41,16] and exchange["omega2"]*29500**2<1,
         "opposite exchange")
    need(labels==[16] and val*5700000**2<1,"direct signal test")
    jade,ink,gold,pale = "#08675f","#163347","#a13e1b","#dce6e8"
    def x(i):
        return 90+20*i
    def ribbon(y,marked,shared):
        return "\n".join(
            f'<rect x="{x(i)-8}" y="{y}" width="16" height="30" rx="2" '
            f'fill="{gold if i==shared else jade if i in marked else pale}"/>'
            for i in range(n))
    ticks = "\n".join(f'<text x="{x(i)}" y="127" fill="{gold if i==v["shared"] else ink}">{i+1}</text>'
                      for i in [0,4,9,14,19,23,29,34,39,46])
    marks = "\n".join(f'<circle cx="{x(i)}" cy="439" r="6.8" fill="{pale}"/>'
                      for i in range(n) if i not in labels)
    u = x(labels[0])
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="558"
 viewBox="0 0 1080 558" role="img" aria-labelledby="title desc">
 <title id="title">Two fixed blocks for 47 sensors in 24 dimensions</title>
 <desc id="desc">The two selections share only sensor 24. For all positive gains,
 one volume is below 1/79,000 of the root mean square of all block volumes.
 A different pair with a swap of 42 and 17 bounds stability. The saved signals
 for the unit rows have equal readings except at sensor 17.</desc>
 <rect width="1080" height="558" fill="#f7f9f8"/>
 <g font-family="Helvetica,Arial,sans-serif" fill="{ink}">
  <text x="44" y="51" font-weight="bold" font-size="34">Two blocks out of {comb(n,m):,}</text>
  <text x="44" y="87" font-size="22">Each strip selects 24 sensors. Only <tspan fill="{gold}" font-weight="bold">sensor 24</tspan> belongs to both.</text>
  <g text-anchor="middle" font-weight="bold" font-size="18">{ticks}</g>
  <g font-size="22" font-weight="bold">
   <text x="44" y="164">A</text><text x="44" y="202">B</text>
  </g>
  {ribbon(141,selection["first"],v["shared"])}
  {ribbon(179,selection["second"],v["shared"])}
  <text x="44" y="255" font-size="24">At any positive gains, the smaller volume is below</text>
  <text x="44" y="295" font-size="26"><tspan fill="{jade}" font-weight="bold" font-size="35">1 / 79,000</tspan> of the root mean square across all blocks.</text>
  <path d="M44 321H1036" stroke="#b2c8cc" stroke-width="2"/>
  <text x="44" y="364" font-weight="bold" font-size="28">What can the sensors distinguish?</text>
  <text x="44" y="401" font-size="22">A different pair gives two signals. With unit rows, only <tspan fill="{gold}" font-weight="bold">sensor 17</tspan> reads differently.</text>
  {marks}
  <path d="M{u} 425l12 14-12 14-12-14Z" fill="{gold}"/>
  <text x="44" y="494" font-size="23">The distance between the readings is less than <tspan font-weight="bold" fill="{gold}">1 / 5,700,000</tspan> of the</text>
  <text x="44" y="528" font-size="23">distance between those signals, allowing for an overall change of sign.</text>
 </g>
</svg>
'''


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    result = svg()
    if p.parse_args().check:
        need(result==(HERE/"two.svg").read_text(),"chart differs from the checked selections")
        print("Both selections, exchange and direct readings verified.")
    else:
        sys.stdout.write(result)
