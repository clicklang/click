import sys,os,re,subprocess
S=os.path.join(os.environ['LANE02'],'')
# minimize seed: bad=binary that refuses/accepts, good = other
seed,A,B=sys.argv[1:4]; wantA=int(sys.argv[4]) if len(sys.argv)>4 else 1; wantB=int(sys.argv[5]) if len(sys.argv)>5 else 0
src=S+os.environ.get('FZ','combo/fz2')+f'/{seed}/'; d=S+f'combo/min/{seed}'; os.makedirs(d,exist_ok=True)
c=open(src+'t.c').read(); k=open(src+'t.click').read()
i=c.index('w.b = &x0;')+len('w.b = &x0;'); body=[l for l in c[i:].strip().rstrip('}').strip().split('\n')]; body=[x.strip() for x in body]; cpre=c[:i]
j=k.index('by {')+4; kl=[l.strip() for l in k[j:].strip().rstrip('}').strip().split('\n')]; kpre=k[:j]; hi=[x.count('step();') for x in kl].index(11); head=' '.join(kl[:hi+1]); tail=kl[-1]; kl=kl[hi+1:-1]
# pair statements with steps
items=[]; ci=0
for l in kl:
    if l=='step();': items.append((body[ci],l)); ci+=1
    else: items.append(('',l))
rest=body[ci:]
claim=re.search(r'ensures result == (\d+);\n\}',kpre).group(1)
def rc(b):
    p=subprocess.run([S+'bin/'+b,'verify','t.click'],cwd=d,capture_output=True,text=True,timeout=60); open(d+'/'+b+'.out','w').write(p.stdout+p.stderr); return p.returncode
def actual(its):
    r=0; v={}
    return None
def write(its,cl):
    open(d+'/t.c','w').write(cpre+'\n  '+'\n  '.join([a for a,_ in its if a]+rest)+'\n}\n')
    open(d+'/t.click','w').write(re.sub(r'(ensures result == )\d+(;\n\})',r'\g<1>'+cl+r'\2',kpre)+'\n  '+head+'\n  '+'\n  '.join(b for _,b in its)+'\n  '+tail+'\n}\n')
def test(its):
    # try claims: original and any sums of reads
    r=0; v={}; 
    for a,_ in its:
        m=re.match(r'(\*\w|\w|u\[0\]) = (\d+);',a)
        if m: v[m[1]]=int(m[2])
        m=re.match(r'(give|giver|refill)\((?:&p, |w, )?(\S+?),? ?(\d+)\);',a.replace('w = ',''))
        m2=re.match(r'r = r \+ (\S+);',a)
        if m2: r+=v.get(m2[1],3 if m2[1]=='u[0]' else 0)
    for cl in {claim,str(r)}:
        write(its,cl)
        if rc(B)==wantB and rc(A)==wantA: return cl
    return None
assert test(items), 'not reproduced'
ch=True
while ch:
    ch=False
    for n in (4,2,1):
        i=0
        while i<len(items):
            t=items[:i]+items[i+n:]
            if test(t): items=t; ch=True
            else: i+=1
cl=test(items); write(items,cl); rc(A); rc(B)
print(seed,'claim',cl); print('  C:',' '.join(a for a,_ in items if a),' '.join(rest)); print('  K:',' '.join(b for _,b in items))
