import os,re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/003316636850/scratchpad'; D=sys.argv[1]; M=D+'_m'; os.makedirs(M,exist_ok=True)
new=re.compile(r'\b(ub|mx|wu)\(')
fs=[]
for f in sorted(os.listdir(D)):
    if f[0]=='T' and f.endswith('.click'):
        t=open(f'{D}/{f}').read().split('\n'); body=t[-2]
        if new.search(body) or re.search(r'\b(ubx|uwr|sbx|umx)\(',open(f'{D}/{f[:-6]}.c').read().split('int f(')[1]): continue
        t=[l for l in t[:-2] if not new.search(l)]+[body,'']
        open(f'{M}/{f}','w').write('\n'.join(t)); open(f'{M}/{f[:-6]}.c','w').write(open(f'{D}/{f[:-6]}.c').read()); fs.append(f)
v=lambda a:subprocess.run([f'{S}/bin/{a[0]}','verify',a[2]],cwd=a[1],capture_output=True).returncode==0
ex=ThreadPoolExecutor(3); m=list(ex.map(v,[('rel-m22',M,f) for f in fs])); n=list(ex.map(v,[('rel-4a6',D,f) for f in fs]))
print('parse on both',len(fs),'master ok',sum(m),'new ok',sum(n)); print('LOST',[f for f,a,b in zip(fs,m,n) if a and not b])
