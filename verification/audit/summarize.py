"""Run from the checkout root after verify.py --replay, using its combined log."""
import csv
from pathlib import Path
import re
import sys
import tomllib

log = Path(sys.argv[1]).read_text()
roots = tomllib.loads(Path('lakefile.toml').read_text())['lean_lib'][0]['roots']
builds = {name: float(value) / (1000 if unit == 'ms' else 1)
          for name, value, unit in re.findall(r'Built (\w+) \(([\d.]+)(ms|s)\)', log)}
rows = re.findall(r'^(\w+): ([\d.]+)s, peak RSS ([\d.]+) MiB, exit (\d+)$', log, re.M)
if len(rows) != len(roots) or {row[0] for row in rows} != set(roots):
    raise ValueError('Replay list differs from project roots')
if any(status != '0' for _, _, _, status in rows):
    raise ValueError('Failed replay')
writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow(['module', 'build_wall_s', 'replay_wall_s', 'replay_rss_MiB', 'source_bytes', 'olean_bytes'])
for name, elapsed, rss, _ in rows:
    src = Path(name + '.lean')
    obj = Path('.lake/build/lib/lean') / (name + '.olean')
    writer.writerow([name, builds.get(name, ''), elapsed, rss, src.stat().st_size, obj.stat().st_size])
