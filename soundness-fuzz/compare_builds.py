#!/usr/bin/env python3
import subprocess,sys,os,shutil,time
D=os.environ['DIFF']; os.makedirs(D,exist_ok=True)
def run(b):
    try: q=subprocess.run([b]+sys.argv[1:],capture_output=True,text=True,timeout=55); return q.returncode,q.stdout,q.stderr
    except subprocess.TimeoutExpired: return -9,'','timeout'
n=run(os.environ['NEW']); o=run(os.environ['OLD'])
open(D+'/count','a').write(f'{o[0]==0:d}{n[0]==0:d}\n')
if (n[0]==0)!=(o[0]==0):
    d=f'{D}/{"lost" if o[0]==0 else "gained"}{time.time_ns()}'; os.makedirs(d); f=sys.argv[-1]
    for x in (f,f[:-5]+'c'):
        if os.path.exists(x): shutil.copy(x,d)
    open(d+'/out','w').write((n if n[0] else o)[1]+(n if n[0] else o)[2])
sys.stdout.write(n[1]); sys.stderr.write(n[2]); sys.exit(n[0] if n[0]>=0 else 101)
