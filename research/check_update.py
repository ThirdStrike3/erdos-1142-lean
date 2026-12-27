"""Recheck the independent arithmetic and numerical evidence, in sequence."""
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
for directory, scripts in [
    ("research/four-covers", ["verify.py", "independent.py"]),
    ("research/five-covers", ["lower.py strengthened.txt", "pair_bound.py", "independent.py", "unique.py", "universal_ten.py"]),
    ("verification/higher/next4", ["compare.py"]),
    ("verification/lean-binary-119", ["check.py"]),
]:
    for cmd in scripts:
        print(directory, cmd, flush=True)
        subprocess.run([sys.executable, "-B", *cmd.split()], cwd=root / directory, check=True)
print("PASS independent checks")
