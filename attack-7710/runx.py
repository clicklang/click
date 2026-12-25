"""=== name T|F lang fns args / source / --- / click"""
import sys,re,os,subprocess,json,shutil
S=os.environ.get('OUT','/tmp/attack-7710')
f=sys.argv[1]; env=dict(os.environ,CLICK_CPP_EXPORTER=os.environ['EXP']); B=os.environ['CLICK']; only=sys.argv[2:]
from concurrent.futures import ThreadPoolExecutor
def go(c):
    h,b=c.split('\n',1); n,e,l,fn=h.split()[:4]
    if only and n not in only: return
    src,k=b.split('\n---\n',1); d=f'{S}/x/{os.path.basename(B)}/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    s='t.cpp' if l=='cpp' else 't.rs'
    open(f'{d}/{s}','w').write(src+'\n'); open(f'{d}/t.click','w').write(f'verifying "{s}";\n'+k)
    u={"language":"c++","args":["-funsigned-char","-ffreestanding","-nostdinc","-nostdinc++"]+[],"exceptions":"noexc" not in h,"sources":{s:dict({"functions":fn.split(',')},**({"exception_behavior":"scalar_int32"} if "scalar" in h else {}))}} if l=='cpp' else {"language":"rust","sources":{s:{}}}
    json.dump({"units":{"u":u}},open(f'{d}/click.project.json','w'))
    r=subprocess.run([B,'capture'],cwd=d,env=env,capture_output=True,text=True,timeout=300)
    if r.returncode: return f'refuse {e} {n}\n    CAPTURE '+' '.join((r.stdout+r.stderr).split())[:600]
    r=subprocess.run([B,'verify','t.click'],cwd=d,env=env,capture_output=True,text=True,timeout=200)
    L=[x for x in (r.stdout+r.stderr).splitlines() if x.strip()]
    return f'{"refuse" if r.returncode else "ACCEPT"} {e} {n}'+('' if not r.returncode else '\n    '+'\n    '.join(L[:200 if only else 4]))
with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
    for r in ex.map(go,re.split(r'^=== ',open(f).read(),flags=re.M)[1:]):
        if r: print(r)
