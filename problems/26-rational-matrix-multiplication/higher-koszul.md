# Degree-three checks of the remaining core subsets

A bounded reproducible experiment over F5 projects one factor to seven
coordinates and applies exterior multiplication from degree three to degree
four. Each simple tensor contributes matrix rank at most 20. A selected set
of size k therefore needs matrix rank greater than 20(k−1) for this test to
certify rank k.

| Selected terms | Cases | Required rank | Best ranks found | Unresolved |
|---:|---:|---:|---:|---:|
| 12 | 4 | 221 | 220 in all four | 4 |
| 13 | 16 | 241 | 240 in all sixteen | 16 |
| 14 | 24 | 261 | 258 in all twenty-four | 24 |

Each case used 24 deterministic projections, cycling through all three
modes. These finite searches leave all 44 cases unresolved. They provide
neither smaller decompositions nor an obstruction to other projections or
methods. No core sizes beyond fourteen were searched by this helper.

The helper includes the existing generic wedge routine without modifying
[eight_koszul.cpp](eight_koszul.cpp). Its preserved SHA256 is
`e4dae5cdf196cbd6b520783a3fd689c1f0a6df7fe904e07178182f8f43d663ee`.
Small `higher-core{k}-p3-certify.txt` summaries pin all inputs, sources and
outputs by SHA256. Best projections and explicit survivors are regenerated
workspace files with `.local.txt` suffixes.

From this directory, run:

```sh
python3 higher_certify.py baseline48.json 12-core-12-survivors.local.txt --size 12 --label core12 --trials 24
python3 higher_certify.py baseline48.json 13-core-13-survivors.local.txt --size 13 --label core13 --trials 24
python3 higher_certify.py baseline48.json 14-core-14-survivors.local.txt --size 14 --label core14 --trials 24
```

The input lists use zero-based original slot indices, with optional `#`
comments. The driver keeps compiled products in `.eight-certify-build`.
