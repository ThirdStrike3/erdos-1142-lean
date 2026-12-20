"""Confirm the coverage audit accepts a real chunk and rejects corrupted logs."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit import audit
from run import intervals


def controls(source):
    lo, hi = next(intervals(52, 50))
    lines = []
    for line in source.read_text().splitlines():
        lines.append(line)
        if line.startswith("result ") and f"hi={hi} " in line:
            break
    original = "\n".join(lines) + "\n"

    with TemporaryDirectory() as directory:
        path = Path(directory) / "chunk.txt"
        path.write_text(original)
        result = audit(path, 52, 467, 50, hi)
        assert (result["lo"], result["hi"]) == (lo, hi)

        mutations = {
            "gap at lower endpoint": original.replace(f"lo={lo}", f"lo={lo+1}", 1),
            "wrong CRT count": re.sub(r"positions=[1-9][0-9]*", "positions=0", original, count=1),
            "unresolved candidate": original.replace("unresolved=0", "unresolved=1", 1),
            "truncated final band": "\n".join(lines[:-1]) + "\n",
        }
        for name, content in mutations.items():
            assert original != content
            path.write_text(content)
            try:
                audit(path, 52, 467, 50, hi)
            except AssertionError:
                print(f"Audit rejected {name}.")
            else:
                raise AssertionError(f"audit accepted {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    controls(parser.parse_args().primary)
