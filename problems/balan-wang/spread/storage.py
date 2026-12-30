"""Publish a complete local trial without replacing a previous record."""
import os
from pathlib import Path
import re
import tempfile


def uncommitted(path):
    """Recognize a private residue, leaving its contents untouched."""
    return (bool(re.fullmatch(r'\.part-[a-z0-9_]{8}', path.name))
            and not path.is_symlink() and path.is_file())


def publish(path, text):
    # The temporary and the completed file live on the same filesystem.
    with tempfile.NamedTemporaryFile('w', dir=path.parent, prefix='.part-',
                                     encoding='utf-8', delete=False) as handle:
        temp = Path(handle.name)
        try:
            handle.write(text)
            handle.flush()
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.link(temp, path)
    finally:
        temp.unlink(missing_ok=True)
