import subprocess,sys,os,re,glob
from concurrent.futures import ThreadPoolExecutor as T
S=os.environ['S']; D='/home/user/click/mdtests/'
fs=[f for f in sorted(glob.glob(D+'*.md')) if re.search(r'free\(|realloc',open(f).read())]
def run(b,f):
    try: r=subprocess.run([S+'/bin/click-'+b,'verify',f],capture_output=True,text=True,timeout=400,env=dict(os.environ,RUST_MIN_STACK='8388608')); return (r.returncode,re.sub(r'\d+\.\d+s','',r.stdout+r.stderr))
    except subprocess.TimeoutExpired: return ('TO','')
def one(f): return f,run('rel363',f),run('370',f)
n=d=0
for f,a,b in T(3).map(one,fs):
    n+=1
    if a!=b: d+=1; print(os.path.basename(f),a[0],b[0],'VERDICT' if a[0]!=b[0] else 'message',flush=True); open(S+'/cmpout/'+os.path.basename(f),'w').write(a[1]+'\n=====370\n'+b[1])
print('done',n,'differ',d)
