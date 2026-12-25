#!/usr/bin/env python3
"""run.py cases.txt bin...  : each case '## name T|F' / C / '---' / click"""
import sys,os,re,subprocess,shutil
S=os.path.join(os.environ['LANE02'],'')
src=open(sys.argv[1]).read(); bins=sys.argv[2:]; stem=os.path.basename(sys.argv[1])[:-4]
pat=os.environ.get('K','')
for m in re.finditer(r'^## (\S+) ([TF])\n(.*?)^---\n(.*?)(?=^## |\Z)',src,re.S|re.M):
    n,w,c,k=m.groups()
    if pat and not re.search(pat,n): continue
    d=S+f'combo/w/{stem}/{n}'; os.makedirs(d,exist_ok=True)
    open(d+'/t.c','w').write(c); open(d+'/t.click','w').write(k if 'verifying' in k else 'verifying "t.c";\n'+k)
    out=[]
    for b in bins:
        try:
            p=subprocess.run([S+'bin/'+b,'verify','t.click'],cwd=d,capture_output=True,text=True,timeout=120)
            t=(p.stdout+p.stderr); rc=p.returncode
        except subprocess.TimeoutExpired: t='TIMEOUT'; rc=-9
        open(d+'/'+b+'.out','w').write(t)
        L=[l.strip() for l in t.split('\n') if l.strip() and not re.match(r'\s*(\||\d+ \||-->|=|~|\^)',l)]
        out.append((b,rc,' / '.join(L[:3])[:260]))
    f0=out[0]; flag='' 
    if f0[1]==0 and w=='F': flag='!!! FALSE ACCEPTED'
    elif f0[1]!=0 and w=='T': flag='refused true'
    if 'panick' in str(out) or f0[1] not in(0,1): flag+=' CRASH?'
    print(f'{n} [{w}] {flag}')
    for b,rc,l in out: print(f'    {b}: {"ok" if rc==0 else rc} {"" if rc==0 else l}')
