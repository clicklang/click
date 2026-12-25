import subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']
def one(f):
    r=[]
    for b in ('mt','t21'):
        try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=280); r.append(p.returncode)
        except subprocess.TimeoutExpired: r.append('time')
        o=p.stdout+p.stderr
    return f,r,('missing resource fact' in o)
fs=open(sys.argv[1]).read().split()
with ThreadPoolExecutor(3) as ex: rs=list(ex.map(one,fs))
from collections import Counter
print(Counter(tuple(r) for _,r,_ in rs))
for f,r,m in rs:
    if r[0]!=r[1] or 'time' in r: print(r,m,f)
