#!/usr/bin/env python3
"""cases file: blocks '=== name [T|F]' then C, '---', then click body. T = true control, F= false claim."""
import sys,re,os,subprocess
from concurrent.futures import ThreadPoolExecutor
S=os.environ.get('OUT','/tmp/attack-7710')
f=sys.argv[1]; only=sys.argv[2:] 
txt=open(f).read()
cases=re.split(r'^=== ',txt,flags=re.M)[1:]
def go(c):
    head,body=c.split('\n',1); name,kind=(head.split()+['?'])[:2]
    if only and name not in only: return None
    csrc,clk=body.split('\n---\n',1)
    d=f'{S}/a/{os.path.basename(f)}/{name}'; os.makedirs(d,exist_ok=True)
    open(f'{d}/t.c','w').write(csrc+'\n')
    pre='' if 'verifying' in clk else 'verifying "t.c";\n'
    open(f'{d}/t.click','w').write(pre+clk)
    try:
        r=subprocess.run([os.environ['CLICK'],'verify',f'{d}/t.click'],capture_output=True,text=True,timeout=120)
        out=(r.stdout+r.stderr).strip(); rc=r.returncode
    except subprocess.TimeoutExpired: out='TIMEOUT';rc=-1
    flag='ACCEPT' if rc==0 else 'refuse'
    bang='  <<<<<<<< !!!' if rc==0 and kind=='F' else ('  (control failed)' if rc!=0 and kind=='T' else '')
    lines=[l for l in out.splitlines() if l.strip()]
    msg='' if rc==0 else ('\n    '+'\n    '.join(lines[:400 if only else 4]))
    return f'{flag} {kind} {name}{bang}{msg}'
with ThreadPoolExecutor(int(os.environ.get("J","3"))) as ex:
    for r in ex.map(go,cases):
        if r: print(r[:6000])
