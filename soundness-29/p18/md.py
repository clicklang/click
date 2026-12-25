import subprocess,os,sys,re,glob
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; a,b=sys.argv[1].split(','); rx=re.compile(sys.argv[2],re.S)
fs=[f for f in sorted(glob.glob(f'{S}/w15/mdtests/*.md')) if rx.search(open(f,errors='replace').read())]
print(len(fs),flush=True)
def v(b,f):
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=60,cwd=f'{S}/w15'); return p.returncode
    except subprocess.TimeoutExpired: return 'T'
with ThreadPoolExecutor(3) as ex:
    n=0
    for f,(x,y) in zip(fs,ex.map(lambda f:(v(a,f),v(b,f)),fs)):
        n+=1
        if x!=y: print(os.path.basename(f),x,y,flush=True)
print('done',n)
