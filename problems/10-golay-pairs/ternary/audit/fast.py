"""Run the C alternative with a private temporary executable."""
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import NamedTemporaryFile

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
HERE = Path(__file__).resolve().parent
with NamedTemporaryFile(delete=False) as temp:
    out = Path(temp.name)
try:
    check_call(["cc", "-O3", "-std=c99", "-Wall", "-Wextra", str(HERE / "search.c"), "-o", str(out)])
    out.chmod(0o700)
    for n in (10, 20, 26):
        ans = check_output([str(out), str(n)], text=True).splitlines()
        assert len(set(ans)) == len(ans)
        data = HERE.parent / "records" / f"normalized-{n}.tsv"
        assert set(data.read_text().splitlines()) == set(ans)
        print(n, "normalized pairs", len(ans), flush=True)
finally:
    out.unlink(missing_ok=True)
