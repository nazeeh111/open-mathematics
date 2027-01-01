"""Make the small integrity file required by the prediction scripts IN A REPLAY ONLY.
All entries come from the new calculation, including the forecast stage receipt.
"""
import hashlib,json,sys
from pathlib import Path
key=sys.argv[1]
files={'words':['notes/words-protocol.md','src/word_layout.py','src/word_predict.py','results/word_forecasts.csv'],
       'sides':['notes/sides-protocol.md','src/side_layout.py','src/side_predict.py','results/side_forecasts.csv']}[key]
for name in files:
    fp=Path(name)
    value=hashlib.sha256(fp.read_bytes()).hexdigest()
    if fp.suffix=='.csv':
        assert value==json.loads(Path('log',fp.stem+'.json').read_text())['output'][fp.name]
    print(value+'  '+name)
