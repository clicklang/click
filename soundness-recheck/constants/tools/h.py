# P(x..) at constants, four ways: direct / through a theorem over variables; P and not P.
import subprocess,os,sys,hashlib,itertools,re
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/398687742438/scratchpad'; B=os.environ.get('CLICK',S+'/clickB')
ENV=dict(os.environ,RUST_MIN_STACK='8388608'); os.makedirs('t',exist_ok=True)
NN=itertools.count()
def go(src,ext='click'):
    f=f't/m{os.getpid()}x{next(NN)}.click'; open(f,'w').write(src)
    r=subprocess.run([B,'verify',f],env=ENV,capture_output=True,text=True,timeout=120); os.remove(f)
    return r.returncode==0,(r.stdout+r.stderr)
def sub(p,vs): 
    for n,(t,c) in vs.items(): p=re.sub(r'\b%s\b'%n,lambda m:c,p)
    return p
def progs(pre,P,vs):
    """vs: name->(type,constant text)"""
    sig=', '.join(f'{n}: {t}' for n,(t,c) in vs.items()); eq=''.join(f' requires {n} == {c};' for n,(t,c) in vs.items())
    args=', '.join(c for t,c in vs.values()); out={}
    for s,Q in (('+',P),('-',f'not ({P})')):
        q=sub(Q,vs)
        out['direct'+s]=f'{pre}\ntheorem d() {{ ensures {q}; }}\n'
        out['var'+s]=f'{pre}\ntheorem v({sig}) {{{eq} ensures {Q}; }}\n'
        out['app'+s]=f'{pre}\ntheorem v({sig}) {{{eq} ensures {Q}; }}\ntheorem d() {{ ensures {q} by {{ apply(v({args})); }} }}\n'
        out['fv'+s]=f'{pre}\ntheorem v({sig}) {{{eq} ensures {q}; }}\n'
        ns=list(vs)
        if len(ns)>1:
            for j,keep in enumerate(ns):
                w={k:v for k,v in vs.items() if k!=keep}
                out[f'mix{j}'+s]=f'{pre}\ntheorem v({sig}) {{{eq} ensures {sub(Q,w)}; }}\n'
        out['gen'+s]=f'{pre}\ntheorem v({sig}) {{ ensures {Q}; }}\ntheorem d() {{ ensures {q} by {{ apply(v({args})); }} }}\n'
    if os.environ.get('FORMS'):
        for s,Q in (('+',P),('-',f'not ({P})')):
            bs=', '.join(f'{n}: {t}' for n,(t,c) in vs.items()); g=' and '.join(f'{n} == {c}' for n,(t,c) in vs.items())
            q=sub(Q,vs); p=sub(P,vs); one,zero=('1','0') if s=='+' else ('0','1')
            out['all'+s]=f'{pre}\ntheorem d() {{ ensures forall ({bs}) {{ {g} implies ({Q}) }}; }}\n'
            out['ifc'+s]=f'{pre}\ntheorem d() {{ ensures (if {p} {{ 1 }} else {{ 0 }}) == {one}; }}\n'
            out['ifv'+s]=f'{pre}\ntheorem v({sig}) {{{eq} ensures (if {P} {{ 1 }} else {{ 0 }}) == {one}; }}\n'
            out['ifZ'+s]=f'{pre}\ntheorem v({sig}) {{{eq} ensures (if {P} {{ (1 : Integer) }} else {{ (0 : Integer) }}) == {one}; }}\n'
            out['fnc'+s]=f'{pre}\nfunction ff({sig}) -> Integer {{ if {P} {{ 1 }} else {{ 0 }} }}\ntheorem d() {{ ensures ff({args}) == {one}; }}\n'
            out['fnv'+s]=f'{pre}\nfunction ff({sig}) -> Integer {{ if {P} {{ 1 }} else {{ 0 }} }}\ntheorem v({sig}) {{{eq} ensures ff({", ".join(vs)}) == {one}; }}\n'
            out['prd'+s]=f'{pre}\npredicate pp({sig}) {{ {P} }}\ntheorem d() {{ ensures {"not " if s=="-" else ""}pp({args}); }}\n'
    return out
def test(a):
    pre,P,vs=a; r={}
    for k,s in progs(pre,P,vs).items():
        if k[:3] in('app','gen') and not r['var'+k[-1]][0]: r[k]=(False,'skip'); continue
        r[k]=go(s)
    r={k:v for k,v in r.items() if v[1]!='skip'}
    pos=[k for k in r if k[-1]=='+' and r[k][0]]; neg=[k for k in r if k[-1]=='-' and r[k][0]]
    ill=[k for k in r if re.match(r'\s*(syntax|type|contract) error',r[k][1])]
    return a,pos,neg,ill,r
OK=[]; ILL=[0]; ILLS={}
def main(cases,show=False):
    n=bad=0
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as p:
        for (pre,P,vs),pos,neg,ill,r in p.map(test,cases):
            n+=1
            if n%100==0: open('t/progress_'+os.path.basename(sys.argv[0]),'w').write(f'{n} {sum(OK)}')
            OK.append(bool(pos or neg)); ILL[0]+=len(ill)==len(r)
            if len(ill)==len(r): m=re.sub(r'\s+',' ',r[ill[0]][1])[:200]; ILLS.setdefault(re.sub(r'a.click|t/\w+.click|:\d+','',m),P)
            t=' '.join(f'{k}:{t}={c}' for k,(t,c) in vs.items())
            if pos and neg: bad+=1; print('CONTRA',P,'|',t,'|',pos,neg,flush=True)
            elif show: print('   ',P,'|',t,'|',pos,neg,('ILL '+r[ill[0]][1].replace('\n',' ')[:160]) if ill else '',flush=True)
    print('cases',n,'some proof',sum(OK),'all ill',ILL[0],'contradictions',bad)
    for m,P in list(ILLS.items())[:25]: print('ILL',P,'=>',m)
