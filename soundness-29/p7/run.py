import os,sys,json,subprocess,re,shutil
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/559362094638/scratchpad'
AP='theorem ne(p: uint8*, q: uint8*) { requires separate(memory(p[0..1]), memory(q[0..1])); ensures p != q by { close(); } }\n'
def inside(a,k,b='b'):
    "claim body: byte k of *a is not b"
    return f'have separate(memory({b}[0..1]), memory((({a} as (uint8 *)) + {k})[0..1])) by {{ close(); }} apply(ne({b}, ({a} as (uint8 *)) + {k})); step_until(function.exit); close();'
C=[]
def case(n,rs,cl): C.append((n,rs,cl))
def near(n,ty,size,decl='',k=None,t=True):
    """is byte k inside a value of ty?  True for k=size-1, false for k=size."""
    pre=decl+f'pub fn t(a: &mut {ty}, b: &mut u8) -> i32 {{ 1 }}\n'
    cty=re.sub(r'\b([A-Z]\w*)\b',lambda m:('u::' if re.search(r'(enum|struct) '+m[1]+r'\b',decl) else '')+m[1],ty)
    f=lambda k:AP+f'fn u::t(a: &mut {cty}, b: &mut u8) -> i32 {{ owns *a; owns *b; ensures b != (a as (uint8 *)) + {k}; }} by {{ {inside("a",k)} }}\n'
    if size: case('T_'+n,pre,f(size-1))
    case('F_'+n,pre,f(size))
def one(c):
    n,rs,cl=c; d=f'{S}/p7/c/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    open(d+'/a.rs','w').write(rs); open(d+'/t.click','w').write('verifying "a.rs";\n'+cl)
    E='enum ' in rs
    if E: cl=cl.replace('u::','')
    open(d+'/t.click','w').write('verifying "a.rs";\n'+cl)
    names=ROOTS.get(n) or re.findall(r'^pub fn (\w+)',rs,re.M)
    json.dump({"units":{"u":{"language":"rust","sources":{"a.rs":{}}}}} if E else {"units":{"u":{"language":"rust","sources":{"a.rs":{}},"functions":names}}} if E else {"units":{"u":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"u","edition":"2021","features":[],"roots":ROOTS.get(n) or ["u::"+m for m in re.findall(r'^pub fn (\w+)',rs,re.M)],"files":["a.rs"]}}}},open(d+'/click.project.json','w'))
    env=dict(os.environ,CLICK_CHARON='/home/user/click/target/charon/debug/charon',RUST_MIN_STACK='8388608')
    b=f'{S}/bin/click-{BIN}'
    r=subprocess.run([b,'capture','.'],cwd=d,env=env,capture_output=True,text=True,timeout=300)
    if r.returncode: return n,'CAP',(r.stderr+r.stdout)[-400:]
    r=subprocess.run([b,'verify','t.click'],cwd=d,env=env,capture_output=True,text=True,timeout=300)
    o=[l for l in (r.stdout+r.stderr).split('\n') if l.strip() and 'baseline' not in l]
    return n,'ok' if r.returncode==0 else 'REF',' | '.join(x.strip() for x in o[:5])[:330]
ROOTS={}
BIN=os.environ.get('BIN','l7')
def main():
    pat=sys.argv[1] if len(sys.argv)>1 else ''
    with ThreadPoolExecutor(4) as ex:
        for n,s,o in ex.map(one,[c for c in C if re.search(pat,c[0])]):
            bad = '<<< BAD' if (s=='ok' and n[0]=='F') else ('<<< lost' if s!='ok' and n[0]=='T' else '')
            print(n,s,bad, o if s!='ok' else '')
