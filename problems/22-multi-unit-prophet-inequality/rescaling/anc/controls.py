"""Check that both arithmetic verifiers detect altered inputs."""
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().parent
    check = run_path(str(source / "check.py"))["main"]
    other = run_path(str(source / "alternate.py"))["bounds"]
    tables = (source / 'tables.txt').read_bytes()
    rows = (source / 'bands.txt').read_text(encoding='ascii').splitlines()
    assert rows[66].split()[:4] == ["22", "1083", "1179", "35000"]

    with TemporaryDirectory() as name:
        home = Path(name)
        (home / 'tables.txt').write_bytes(tables)

        def trial(label, data, expected):
            (home / 'bands.txt').write_text('\n'.join(data) + '\n', encoding='ascii')
            try:
                check(home=home)
            except ValueError as exc:
                if str(exc) != expected:
                    raise
            else:
                raise AssertionError(label + ' passed the integer test')
            try:
                other(home)
            except AssertionError:
                pass
            else:
                raise AssertionError(label + ' passed the rational test')
            print('Both rejected', label)

        for col, value, label, error in [
            (-1, 1435, "an understated price in row 67", "moment"),
            (-1, 1437, "a price exceeding the margin in row 67", "net comparison"),
            (7, 992945, "an inflated space factor", "space scale"),
            (6, 7, "an insufficient logarithm bound", "logarithm"),
            (5, 783, "an insufficient time shift", "time scale"),
            (1, 1084, "a missing capacity", "gap or overlap"),
            (1, 1082, "a duplicated capacity", "gap or overlap"),
            (4, 34, "a false square root", "geometry"),
        ]:
            parts = rows[66].split()
            parts[col] = str(value)
            trial(label, [*rows[:66], ' '.join(parts), *rows[67:]], error)
        trial("the missing final band", rows[:-1], "file lengths")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use python3 -I -B controls.py")
    main()
