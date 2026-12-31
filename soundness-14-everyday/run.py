import sys,subprocess
from concurrent.futures import ThreadPoolExecutor as P
import os
N=sorted(os.listdir('everyday'))
def ok(b,n):
    try: return subprocess.run([b,'verify',f'everyday/{n}/t.click'],capture_output=True,timeout=200).returncode
    except subprocess.TimeoutExpired: return 'T'
with P(4) as p: R=list(p.map(lambda n:[ok(b,n) for b in sys.argv[1:]],N))
print(len(N),[sum(r[i]==0 for r in R) for i in range(len(sys.argv)-1)])
for n,r in zip(N,R):
    if len(set(r))>1: print(n,*r)
