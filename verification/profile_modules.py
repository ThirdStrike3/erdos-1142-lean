"""Measure every published local certificate module with pinned Leanchecker."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time
import tomllib

dest = Path(sys.argv[1])
dest.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS="1")
roots = tomllib.loads(Path("lakefile.toml").read_text())["lean_lib"][0]["roots"]
for name in roots:
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with (dest / f"{name}.log").open("w") as log:
        proc = subprocess.run(["lake", "env", "leanchecker", "-v", name],
                              env=env, stdout=log, stderr=subprocess.STDOUT)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps(dict(module=name, user=round(after.ru_utime-before.ru_utime,3),
        system=round(after.ru_stime-before.ru_stime,3), elapsed=round(time.monotonic()-start,3),
        status=proc.returncode)), flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)
