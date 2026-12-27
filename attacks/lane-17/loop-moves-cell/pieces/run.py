import subprocess,os,sys,collections
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/003316636850/scratchpad'; D=sys.argv[1]; B=sys.argv[2:]
fs=sorted(f for f in os.listdir(D) if f.endswith('.click'))
def v(a):
    b,f=a; r=subprocess.run([f'{S}/bin/{b}','verify',f],cwd=D,capture_output=True,text=True); t=r.stdout+r.stderr
    why='ok' if r.returncode==0 else 'join' if 'state join' in t else 'syntax' if 'syntax error' in t or 'type error' in t else 'missing' if 'missing resource' in t else 'other'
    return why
ex=ThreadPoolExecutor(2); res={b:dict(zip(fs,ex.map(v,[(b,f) for f in fs]))) for b in B}
for b in B: print(b,sorted(collections.Counter((f[0],w) for f,w in res[b].items()).items()))
for b in B: print(b,'FALSE',[f for f in fs if f[0]=='X' and res[b][f]=='ok'][:12])
for b in B[1:]: print('lost',b,[f for f in fs if f[0]!='X' and res[B[0]][f]=='ok' and res[b][f]!='ok'][:20])
