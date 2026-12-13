"""Run from any directory. Optional --replay rechecks all local modules."""
import os
from pathlib import Path
import subprocess
import sys

from generate_listed import modules
from generate_ternary import GROUPS
from generate_progression import BANDS, certificate_modules

root = Path(__file__).resolve().parent
os.chdir(root)
tools = root / ".tools"
local_toolchain = {"linux": "lean-4.30.0-linux", "win32": "lean-4.30.0-windows"}
toolchain = local_toolchain.get(sys.platform)
paths = [str(tools / toolchain / "bin")] if toolchain else []
os.environ["PATH"] = os.pathsep.join([*paths, str(tools / "cmd"), os.environ["PATH"]])
os.environ.setdefault("LEAN_NUM_THREADS", "1")
os.environ["MATHLIB_CACHE_DIR"] = str(tools / "cache")
subprocess.run([sys.executable, "-m", "unittest", "-v"], check=True)
subprocess.run(["lake", "build"], check=True)
if "--replay" in sys.argv:
    subprocess.run(["lake", "env", "leanchecker", "-v", "PowerRelations", "Sieve", "Certificate",
                    "Segment", "Certificate52", "Certificate53", "Certificate59",
                    "Certificate61", "Extension64", "Certificate66", "Certificate77",
                    "Progression", "CriticalPrimes", "TargetReductions", "ProgressionFast", "ProgressionControls",
                    *(module for bit in BANDS for module in certificate_modules(bit)), "Proof", "RepresentationCounts",
                    "PowerCover", "TernarySmall", *(f"TernaryTo{end}" for _, end in GROUPS), "Ternary",
                    "ListedCover", *modules()],
                   check=True)
