import sys,re,os,subprocess
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/903011107702/scratchpad'
B=os.environ.get('CLICK','/home/user/click/target/debug/click')
src=open(sys.argv[1]).read(); filt=sys.argv[2] if len(sys.argv)>2 else ''
batch=os.path.basename(sys.argv[1]).split('.')[0]
cases=[]
for blk in re.split(r'(?m)^=== ',src)[1:]:
    head,body=blk.split('\n',1); name,want=head.split()
    c,k=(body.split('---\n',1)+[''])[:2] if '---\n' in body else ('',body)
    if filt in name: cases.append((name,want,c,k))
def go(t):
    name,want,c,k=t; d=f'{S}/w/{os.path.basename(B)}/{batch}/{name}'; os.makedirs(d,exist_ok=True)
    if c.strip():
        open(d+'/t.c','w').write(c)
        k='verifying "t.c";\n'+k
        if '@TOP' in k: k=k.replace('verifying "t.c";\n','',1).replace('@TOP','verifying "t.c";')
    open(d+'/t.click','w').write(k)
    try: r=subprocess.run([B,'verify','t.click'],cwd=d,capture_output=True,text=True,timeout=60); rc=r.returncode; o=r.stdout+r.stderr
    except subprocess.TimeoutExpired: rc='TO'; o=''
    return name,want,rc,o
with ThreadPoolExecutor(3) as ex:
    for name,want,rc,o in ex.map(go,cases):
        acc=rc==0
        flag='ok ' if acc==(want=='true') else ('!!! ACCEPTED FALSE' if acc else '?control refused')
        print(f'{flag} {name} want={want} rc={rc}')
        if not acc: print('    '+'\n    '.join(o.strip().splitlines()[:int(os.environ.get('L','6'))]))
