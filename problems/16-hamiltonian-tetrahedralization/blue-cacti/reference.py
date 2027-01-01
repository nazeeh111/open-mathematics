"""Read the companion source by path. It is never changed."""

import sys
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def load_forest(path):
    folder = Path(path).resolve()
    sys.path.insert(0, str(folder))
    spec = spec_from_file_location("peer_forest", folder / "check.py")
    peer = module_from_spec(spec)
    spec.loader.exec_module(peer)
    sys.path.pop(0)
    return peer
