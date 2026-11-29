"""Group band targets using numerical volumes and mark census identifications."""

import argparse
from collections import defaultdict
import json
from pathlib import Path

import regina
import snappy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path, nargs="+")
    parser.add_argument("--directory", type=Path, required=True)
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True)
    by_diagram = {}
    for path in args.logs:
        for line in path.read_text().splitlines():
            try:
                result = json.loads(line)
            except ValueError:
                continue
            if result.get("tau") == 0 and result.get("epsilon") == 0:
                pd = result["simplified_pd"]
                signature = regina.Link.fromPD([[value + 1 for value in crossing] for crossing in pd]).sig()
                by_diagram.setdefault(signature, (path.name, result))
    volume_buckets = defaultdict(list)
    for file, result in by_diagram.values():
        link = snappy.Link(result["simplified_pd"])
        exterior = link.exterior()
        volume = round(float(exterior.volume()), 6)
        volume_buckets[result["determinant"], volume].append((file, result))
    for (determinant, volume), entries in sorted(volume_buckets.items()):
        entries.sort(key=lambda entry: len(entry[1]["simplified_pd"]))
        file, sample = entries[0]
        link = snappy.Link(sample["simplified_pd"])
        exterior = link.exterior()
        identifications = [m.name() for m in exterior.identify(extends_to_link=True)]
        path = args.directory / f"{determinant}-{volume:.6f}.json"
        path.write_text(json.dumps(sample["simplified_pd"]) + "\n")
        print(json.dumps({
            "determinant": determinant, "approximate_volume": volume,
            "diagram_signatures": len(entries), "file": file, "diagram": sample["diagram"],
            "band": sample["band"], "strand_under_band": sample["strand_under_band"],
            "half_twists": sample["half_twists"], "crossings": len(sample["simplified_pd"]),
            "identified": identifications, "triangulation": exterior.triangulation_isosig(),
            "pd_fixture": path.name,
        }), flush=True)


if __name__ == "__main__":
    main()
