import subprocess,os,sys,collections
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/003316636850/scratchpad'; D=sys.argv[1]; B=sys.argv[2:]
fs=sorted(f for f in os.listdir(D) if f.endswith('.click'))
def v(a):
    b,f=a; r=subprocess.run([f'{S}/bin/{b}','verify',f],cwd=D,capture_output=True,text=True,timeout=400); t=r.stdout+r.stderr
    return 'ok' if r.returncode==0 else 'syntax' if 'syntax error' in t or 'type error' in t else 'internal' if 'internal error' in t or 'panicked' in t else 'freed' if 'freed' in t else 'missing' if 'missing resource' in t else 'other'
ex=ThreadPoolExecutor(3); res={b:dict(zip(fs,ex.map(v,[(b,f) for f in fs]))) for b in B}
for b in B: print(b,sorted(collections.Counter((f[0],w) for f,w in res[b].items()).items()))
for b in B: print(b,'FALSE',[f[:-6] for f in fs if f[0]=='F' and res[b][f]=='ok'])
for b in B[-1:]: print('T refused',b,[(f[:-6],res[b][f]) for f in fs if f[0]=='T' and res[b][f]!='ok'][:60])
for b in B[1:]: print('gained',b,[f[:-6] for f in fs if res[B[0]][f]!='ok' and res[b][f]=='ok']); print('lost',b,[f[:-6] for f in fs if res[B[0]][f]=='ok' and res[b][f]!='ok'])

b=B[-1]; good={f[2:-6] for f in fs if f[0]=='T' and res[b][f]=='ok'}; iso=[f for f in fs if f[0]=='F' and '_'.join(f[2:-6].split('_')[:2]) in good]
print('prefixes that verify',len(good),'isolated F',len(iso),'accepted',[f for f in iso if res[b][f]=='ok'])
