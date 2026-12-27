import os,subprocess,sys,collections,re
from concurrent.futures import ThreadPoolExecutor
S=os.environ['CLICK_BINS']; D=sys.argv[1]; B=sys.argv[2:]; fs=sorted(f[:-6] for f in os.listdir(D) if f.endswith('.click'))
def v(a):
    r=subprocess.run([f'{S}/{a[0]}','verify',a[1]+'.click'],cwd=D,capture_output=True,text=True); t=r.stdout+r.stderr
    return r.returncode==0,' '.join(x.strip() for x in t.split('\n') if x.strip() and not re.search(r'^assumptions|baseline|error:$|click:\d+:\d+ ',x))[:230]
R={b:dict(zip(fs,ThreadPoolExecutor(4).map(v,[(b,f) for f in fs]))) for b in B}
for b in B:
    print('==',b,{k:f"{sum(R[b][f][0] for f in fs if f[0]==k)}/{sum(f[0]==k for f in fs)}" for k in sorted({f[0] for f in fs})})
    if b!=B[0]: print('  correct lost:',[f for f in fs if f[0] in 'CW' and R[B[0]][f][0] and not R[b][f][0]]); print('  false still accepted:',[f for f in fs if f[0]=='F' and R[b][f][0]])
if len(B)==1:
    for f in fs: print('ok ' if R[B[0]][f][0] else 'NO ',f,'' if R[B[0]][f][0] else R[B[0]][f][1])
