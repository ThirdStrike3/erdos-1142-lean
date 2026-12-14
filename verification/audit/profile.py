import os, subprocess, sys, time
from pathlib import Path
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
os.environ.update(LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
for name in sys.argv[2:]:
    src = Path(name+'.lean').resolve()
    obj = out/(name+'.olean')
    for cmd in [['lean','-o',str(obj),str(src)], ['leanchecker','-v',name]]:
        start = time.monotonic()
        with (out/(name+'.'+cmd[0]+'.log')).open('w') as log:
            p = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT,
                                 cwd=out if cmd[0]=='leanchecker' else '.')
            _,status,r = os.wait4(p.pid,0)
            p.returncode = os.waitstatus_to_exitcode(status)
        print(name,cmd[0],p.returncode,round(time.monotonic()-start,3),
              round(r.ru_utime,3),r.ru_maxrss,src.stat().st_size,
              obj.stat().st_size if obj.exists() else '-',flush=True)
        if p.returncode: sys.exit(p.returncode)
