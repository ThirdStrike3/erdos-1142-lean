"""Reproduce the bounded base-3 search, with complete lines for each checked band."""
import argparse
import subprocess

LOWER_EXPONENT = 45
MAX_EXPONENT = 52
DEFAULT_EXPONENT = 50
CHUNK = 10**22


def intervals(exponent, lower_exponent=LOWER_EXPONENT):
    lo = 3**lower_exponent + 1
    for k in range(lower_exponent + 1, exponent + 1):
        end = 3**k
        while lo <= end:
            hi = min(end, lo + CHUNK - 1)
            yield lo, hi
            lo = hi + 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable")
    parser.add_argument("--exponent", type=int, choices=range(46, MAX_EXPONENT + 1),
                        default=DEFAULT_EXPONENT)
    parser.add_argument("--from-exponent", type=int, default=LOWER_EXPONENT)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not LOWER_EXPONENT <= args.from_exponent < args.exponent:
        parser.error("require 45 <= from-exponent < exponent")
    for lo, hi in intervals(args.exponent, args.from_exponent):
        cmd = [args.executable, str(lo), str(hi), str(args.threads)]
        if args.check:
            cmd.append("check")
        subprocess.run(cmd, check=True)
