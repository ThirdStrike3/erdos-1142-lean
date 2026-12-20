"""Run both sieve configurations and retain only their common completed prefix."""
import argparse
from pathlib import Path
import subprocess
from time import monotonic

from run import intervals


def search_pair(executable, directory, seconds, threads, through):
    directory.mkdir(parents=True, exist_ok=True)
    started = monotonic()
    with (directory / "primary.txt").open("x") as primary, (directory / "check.txt").open("x") as check:
        for lo, hi in intervals(52, 50):
            cmd = [executable, str(lo), str(hi), str(threads)]
            logs = [subprocess.check_output(cmd + extra, text=True) for extra in ([], ["check"])]
            for out, log in zip((primary, check), logs):
                out.write(log)
                out.flush()
            if hi == through or (seconds and monotonic() - started >= seconds):
                break


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--seconds", type=float, default=0,
                        help="stop after the first complete pair at or beyond this duration")
    parser.add_argument("--through", type=int, default=3**52,
                        help="stop at this exact chunk boundary")
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    if not any(hi == args.through for _, hi in intervals(52, 50)):
        parser.error("through must be a chunk boundary")
    search_pair(args.executable, args.directory, args.seconds, args.threads, args.through)
