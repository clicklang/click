import re,glob,os,sys
def strip(c): return re.sub(r'/\*.*?\*/|//[^\n]*','',c,flags=re.S)
def globs(c):
    c=strip(c); out=set(); depth=0; cur=''
    c=re.sub(r'^\s*#.*$','',c,flags=re.M)
    for ch in c:
        if ch=='{': depth+=1; cur+= '{' if depth==1 else ''; continue
        if ch=='}':
            depth-=1
            if depth==0: cur+='}'
            continue
        if depth: continue
        if ch==';' or (ch=='}'): 
            d=cur.strip(); cur=''
            if d.count('{') and re.search(r'\)\s*\{\}',d): d=re.split(r'\)\s*\{\}',d)[-1].strip()
            if not d or d.startswith('typedef') : continue
            const=re.match(r'^(static |extern )*const (?!.*\*)',d+' ') or '* const' in d
            head=re.split(r'=',d)[0]
            if '(' in head and not re.search(r'\(\s*\*',head): continue
            if const: continue
            for part in head.replace('{}','').split(','):
                m=re.search(r'(\w+)\s*(\[[^\]]*\]\s*)*$',part.strip())
                if m and len(re.findall(r'\w+',head))>1 and not re.match(r'^(struct|union|enum)\s+\w+$',head.strip().replace('{}','').strip()): out.add(m[1])
            continue
        cur+=ch
    return out
def contracts(k):
    k=re.sub(r'//[^\n]*','',k)
    for m in re.finditer(r'(?:^|\n)\s*((?:extern |static |contract )*[\w:<>\*& ]*?\b([\w:]+)\s*\(([^{};]*)\)[^{};]*)\{',k):
        if re.match(r'\s*(theorem|function|resource|spec|abstract|if|have|loop)\b',m[1]): continue
        i=m.end(); d=1; j=i
        while j<len(k) and d: d+={'{':1,'}':-1}.get(k[j],0); j+=1
        yield m[2],m[3],k[i:j-1],m[1].strip()
hits=[]; allc=[]
def scan(name,c,k):
    g=globs(c)
    if not g: return
    for fn,par,body,head in contracts(k):
        ps=set(re.findall(r'(\w+)\s*(?:,|$)',par))
        cl=[x.strip() for x in body.split(';')]
        for v in g-ps:
            con=[x for x in cl if re.match(r'(consumes|requires consumes)\b',x) and re.search(rf'\b{v}\b',x)]
            if not con: continue
            back=[x for x in cl if re.match(r'(produces|ensures produces)\b',x) and re.search(rf'\b{v}\b',x)]
            ens=[x for x in cl if x.startswith('ensures') and not re.match(r'ensures (produces|owns)',x) and re.search(rf'\b{v}\b',re.sub(r'old\([^()]*(\([^()]*\))*[^()]*\)','',x))]
            (hits if ens else allc).append((name,fn,v,con,back,ens))
for f in sorted(glob.glob('mdtests/**/*.md',recursive=True)+glob.glob('docs/**/*.md',recursive=True)):
    t=open(f).read()
    c='\n'.join(re.findall(r'```(?:c|cpp)\b[^\n]*\n(.*?)```',t,re.S)); k='\n'.join(re.findall(r'```click[^\n]*\n(.*?)```',t,re.S)); scan(f,c,k)
for f in sorted(glob.glob('**/*.click',recursive=True)):
    if f.startswith('mdtests/') or f.startswith('target/'): continue
    d=os.path.dirname(f); c='\n'.join(open(x,errors='ignore').read() for x in glob.glob(d+'/**/*.[ch]',recursive=True)); scan(f,c,open(f).read())
print('consumes a writable global:',len({(a[0],a[1]) for a in hits+allc}),'functions in',len({a[0] for a in hits+allc}),'files'); print('with an ensures about it:',len({(a[0],a[1]) for a in hits}))
for h in hits: print('E',h)
for h in allc: print('-',h[:5])
print('=== through resources')
def res(k):
    for m in re.finditer(r'\bresource\s+([\w:]+)\s*(?:<[^>]*>)?\s*\(([^)]*)\)[^{;]*\{',k):
        i=m.end(); d=1; j=i
        while j<len(k) and d: d+={'{':1,'}':-1}.get(k[j],0); j+=1
        yield m[1],m[2],k[i:j-1]
nc=0; cand=[]
def scan2(name,c,k):
    global nc
    g=globs(c); cs=list(contracts(k)); nc+=len(cs)
    if g and re.search(r'\bconsumes\b',k): cand.append(name)
    R={}
    for n,p,b in res(k):
        ps=set(re.findall(r'(\w+)\s*:',p)); hit={v for v in g-ps if re.search(rf'(?<![.>\w]){v}\b',b)}
        if hit: R[n]=hit
    ch=True
    while ch:
        ch=False
        for n,p,b in res(k):
            for r in list(R):
                if n!=r and re.search(rf'\b{re.escape(r)}\s*\(',b) and not R[r]<=R.get(n,set()): R[n]=R.get(n,set())|R[r]; ch=True
    for fn,par,body,head in cs:
        for x in body.split(';'):
            x=x.strip()
            for r in R:
                if x.startswith('consumes') and re.search(rf'\b{re.escape(r)}\s*\(',x): 
                    e=[y.strip() for y in body.split(';') if y.strip().startswith('ensures') and any(re.search(rf'(?<![.>\w]){v}\b',y) for v in R[r])]
                    print('R','ENS' if e else '-',name,fn,x[:70],sorted(R[r])[:4],e[:2])
for f in sorted(glob.glob('mdtests/**/*.md',recursive=True)):
    t=open(f).read(); scan2(f,'\n'.join(re.findall(r'```(?:c|cpp)\b[^\n]*\n(.*?)```',t,re.S)),'\n'.join(re.findall(r'```click[^\n]*\n(.*?)```',t,re.S)))
for f in sorted(glob.glob('**/*.click',recursive=True)):
    if f.startswith(('mdtests/','target/')): continue
    d=os.path.dirname(f); scan2(f,'\n'.join(open(x,errors='ignore').read() for x in glob.glob(d+'/**/*.[ch]',recursive=True)),open(f).read())
print('contracts parsed',nc,'files with a writable global and consumes',len(cand)); open('/tmp/claude-0/s/559362094638/scratchpad/p13/cand','w').write('\n'.join(cand))
