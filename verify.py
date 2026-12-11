"""Run from any directory. Optional --replay rechecks all local modules."""
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
tools = root / ".tools"
os.environ["PATH"] = os.pathsep.join([str(tools / "lean-4.30.0-windows/bin"),
                                     str(tools / "cmd"), os.environ["PATH"]])
os.environ["MATHLIB_CACHE_DIR"] = str(tools / "cache")
subprocess.run([sys.executable, "-m", "unittest", "-v"], check=True)
subprocess.run(["lake", "build"], check=True)
if "--replay" in sys.argv:
    subprocess.run(["lake", "env", "leanchecker", "-v", "Sieve", "Certificate",
                    "Segment", "Certificate52", "Proof"],
                   check=True)
