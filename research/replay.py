"""Sequential build and kernel replay. Run with lake env python3 research/replay.py."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent.parent
dirs = [root / s for s in ("research/modular-covers", "research/four-covers", "research/five-covers",
                            "research/six-covers", "research/uniform-tests", "verification/factorial", "verification/odd-extensions", "verification/higher/next4", "verification/lean-binary-119", ".")]


def check(targets, build):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
    modules = []

    def visit(name):
        if name in modules:
            return
        source = next(d / (name + ".lean") for d in dirs if (d / (name + ".lean")).exists())
        code = source.read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import (\w+)\s*$", code, re.M):
            if dep not in {"Mathlib", "Std", "Lean", "Init"}:
                visit(dep)
        print("Building", name, flush=True)
        obj = build / (name + ".olean")
        if not obj.exists():
            command = ["lean", "--root=" + str(source.parent), "-o", str(obj)]
            # Build only the closed search algorithm as a shared library.
            # No downloaded binaries, cache, or changes to the proof terms.
            fast = env.get("LEAN_FAST_SEARCH") == "1"
            suffix = ".dll" if os.name == "nt" else (".dylib" if sys.platform == "darwin" else ".so")
            plugin = build / ("TransversalCore" + suffix)
            core = build / "TransversalCore.c"
            if fast and name == "TransversalCore":
                command.extend(["-c", str(core)])
            if fast and name in {"SixSearch", "SixDirect"}:
                command.append("--plugin=" + str(plugin))
            subprocess.run(command + [str(source)], env=env, check=True)
            if fast and name == "TransversalCore":
                flags = [] if os.name == "nt" else ["-fPIC"]
                subprocess.run(["leanc", "-shared", "-O3", *flags, "-o", str(plugin), str(core)],
                               env=env, check=True)
        modules.append(name)

    for target in targets:
        visit(target)
    print("Kernel replay", len(modules), "modules", flush=True)
    subprocess.run(["leanchecker", "-v", *modules], env=env, check=True)
    print("PASS", *targets, flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        check(sys.argv[1:] or ["CoverFiniteUniversal", "FourOptimal", "NextFour", "Band118Terms", "NextOdd"], Path(td))
