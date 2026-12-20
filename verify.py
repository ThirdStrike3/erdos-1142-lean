"""Run from any directory. Optional --replay rechecks all local modules."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

from generate_listed import modules
from generate_ternary import EXTENSION_GROUPS, GROUPS
from generate_progression import BANDS, certificate_modules


def replay(module):
    start = monotonic()
    print(f"Checking {module}", flush=True)
    # Start from a clean process so each module releases its imported
    # environments and kernel allocations before the next module.
    command = ["lake", "env", "leanchecker", "-v", module]
    peak = ""
    if sys.platform == "linux":
        with subprocess.Popen(command) as process:
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
            status = process.returncode
        peak = f", peak RSS {usage.ru_maxrss / 1024:.1f} MiB"
    else:
        status = subprocess.run(command).returncode
    print(f"{module}: {monotonic() - start:.2f}s{peak}, exit {status}", flush=True)
    if status:
        raise subprocess.CalledProcessError(status, command)


def main():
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
        replay_modules = [
            "PowerRelations", "Sieve", "Certificate", "Segment", "Certificate52",
            "Certificate53", "Certificate59", "Certificate61", "Extension64",
            "Certificate66", "Certificate77", "Progression", "CriticalPrimes",
            "TargetReductions", "ProgressionFast", "ProgressionControls",
            *(module for bit in BANDS for module in certificate_modules(bit)),
            "Proof", "RepresentationCounts", "PowerCover", "TernarySmall",
            *(f"TernaryTo{end}" for _, end in GROUPS), "Ternary",
            *(f"TernaryTo{end}" for _, end in EXTENSION_GROUPS), "Ternary44", "Ternary45",
            "ListedCover", *modules(),
            "EvenCounts", "Base4To19", "Base4Witness", "Base4Exact",
        ]
        workers = int(os.environ.get("ERDOS_REPLAY_JOBS", "1"))
        if workers == 1:
            for module in replay_modules:
                replay(module)
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                for _ in pool.map(replay, replay_modules):
                    pass


if __name__ == "__main__":
    main()
