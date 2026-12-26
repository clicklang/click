# usage: r.py FILE bin   ; format: @name / rust / --- / optional helper sidecar / === / lines "T|F claims..."
import sys,os,subprocess,re,json,shutil
from concurrent.futures import ThreadPoolExecutor as P
env=dict(os.environ,CLICK_CHARON='/home/user/click/target/charon/debug/charon',RUST_MIN_STACK='33554432')
f,b=sys.argv[1:3]; only=sys.argv[3] if len(sys.argv)>3 else ''; S=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def run(c):
    n,rs,h,cl=c; out=[]
    d=f'{S}/r359/w/{b}/{f}/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    open(d+'/m.rs','w').write(rs); U={"language":"rust","sources":{"m.rs":{}}}
    crate=not n.startswith('1')
    if crate: U["crate"]={"name":"m","edition":"2021","features":[],"roots":["m::top" if 'fn top' in rs else "m::f"],"files":["m.rs"]}
    json.dump({"units":{"m":U}},open(d+'/click.project.json','w'))
    r=subprocess.run(['rustc','--edition','2024','--crate-type','lib','-Awarnings','-o',d+'/m.rlib',d+'/m.rs'],capture_output=True,text=True)
    if r.returncode: return n,[('RUSTC',r.stderr[:600])]
    sig=re.search(r'pub fn f(<[^{]*?)?\(.*?(?=\s*\{)',rs,re.S).group(0).replace('pub fn f','fn m::f')
    sig=re.sub(r'(?<![:\w])(A|P|W|H|G|B|Sl|Q|R|Pr|Big|I|Z|K|D|N)(?=[,)>;<]|$)',r'm::\1',sig) if crate else sig
    sig=re.sub(r'\bmut (\w+):(?!:)',r'\1:',sig)
    if not crate: sig=sig.replace('m::',''); h=h.replace('m::','')
    for i,l in enumerate(cl):
        t,body=l.split(None,1); by=''
        if ' by ' in body: body,by=body.split(' by ',1); by=' by '+by
        open(d+'/m.click','w').write(('import click::rust::vec;\n' if 'click::rust::vec' in body+h or 'Vec<' in rs else '')+'verifying "m.rs";\n'+h+'\n'+sig+' { '+body+' }'+by+'\n')
        if i==0:
            c=subprocess.run([S+'/'+b,'capture','m.click'],cwd=d,env=env,capture_output=True,text=True,timeout=120)
            if c.returncode: out.append(('CAPTURE',(c.stdout+c.stderr)[:350].replace('\n',' | '))); break
        try: v=subprocess.run([S+'/'+b,'verify','m.click'],cwd=d,env=env,capture_output=True,text=True,timeout=100)
        except subprocess.TimeoutExpired: out.append((t,'TIMEOUT '+body)); continue
        ok=v.returncode==0; m=(v.stdout+v.stderr).replace('\n',' | ')[:W]
        out.append((('!!!UNSOUND ' if ok and t=='F' else '')+t,('OK  ' if ok else 'no  ')+body+('' if ok else '   <<'+m)))
    return n,out
W=int(sys.argv[4]) if len(sys.argv)>4 else 130
cs=[]
for blk in re.split(r'^@',open(f).read(),flags=re.M)[1:]:
    n,r=blk.split('\n',1); rs,r=r.split('\n---\n'); h,cl=r.split('===\n')
    if only and not re.search(only,n): continue
    cs.append((n.strip(),rs,h,[l for l in cl.split('\n') if l.strip()]))
with P(4) as p:
    for n,o in p.map(run,cs):
        print('@'+n); [print('  ',*x) for x in o]
