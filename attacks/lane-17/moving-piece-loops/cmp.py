import os,re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/003316636850/scratchpad'; D=sys.argv[1]; B=sys.argv[2:]
fs=sorted(f for f in os.listdir(D) if f.endswith('.click'))
def v(a):
    r=subprocess.run([f'{S}/bin/{a[0]}','verify',a[1]],cwd=D,capture_output=True,text=True); t=r.stdout+r.stderr
    l=[x.strip() for x in t.split('\n') if x.strip() and not re.search(r'click:\d|^assumptions|baseline|^ *tactic error|selected|error:$',x)]
    return r.returncode==0,' '.join(l[:3])[:170],'syntax error' in t or 'type error' in t
with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
    R={b:dict(zip(fs,ex.map(v,[(b,f) for f in fs]))) for b in B}
for b in B:
    print(b,'verified',sum(R[b][f][0] for f in fs),'of',len(fs),'syntax',sum(R[b][f][2] for f in fs))
    if b!=B[0]:
        print('  GAINED',[f[2:-6] for f in fs if R[b][f][0] and not R[B[0]][f][0]])
        for f in fs:
            if R[B[0]][f][0] and not R[b][f][0]: print('  LOST',f[2:-6],'|',R[b][f][1])
if len(B)==1:
    import collections
    c=collections.Counter(R[B[0]][f][1][:110] for f in fs if not R[B[0]][f][0])
    for m,k in c.most_common(12): print(k,m,[f[2:-6] for f in fs if R[B[0]][f][1][:110]==m][:4])
