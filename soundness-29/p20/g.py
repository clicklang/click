import random,subprocess,os,sys,re
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']
TY={'int':('int32',-2**31,2**31-1),'unsigned':('uint32',0,2**32-1),'long':('int64',-2**63,2**63-1),'unsigned long':('uint64',0,2**64-1),'short':('int16',-2**15,2**15-1),'unsigned char':('uint8',0,255),'signed char':('int8',-128,127)}
def lit(v,t): return ('((unsigned long)%dUL)'%v if t=='unsigned long' else '(-%dL-1)'%(-v-1) if v<0 else '%dL'%v)
def ck(v): return str(v) if v>=0 else f'0 - {-v}'
def term(R,vs):
    v=R.choice(vs)[0]; k=R.random(); c=R.randint(1,3)
    if k<.4: return v
    if k<.52: return f'({R.choice(["short","unsigned char","signed char","int","long","unsigned","unsigned long"])}){v}'
    if k<.64: return f'({v} {R.choice("+-")} {c})'
    if k<.7: return f'({v} * {c})'
    if k<.76: return f'({v} & {R.choice([1,2,3])})'
    if k<.82: return f'({v} % {R.choice([2,3,4])})'
    if k<.87: return f'({v} >> {c})'
    if k<.93 and len(vs)>1: return f'({vs[0][0]} {R.choice("+-")} {vs[1][0]})'
    return str(R.randint(0,3))
def prog(seed):
    R=random.Random(seed*31+5); N=R.randint(2,5); vs=[]
    for v in 'ij'[:R.choice([1,1,2])]:
        t=R.choice(list(TY)); k,lo,hi=TY[t]; w=R.randint(0,4)
        a=R.choice([0,0,0,0,1,1,2,-1,-2,-N,hi-w,lo,2**32-1,2**32,2**16,256,2**61,2**31,2**60]) if R.random()<.35 else R.choice([0,0,1])
        a=max(lo,min(a,hi-w)); vs.append((v,t,k,a,a+w))
    parts=[(R.choice('++-') if n else '+',term(R,vs)) for n in range(R.choice([1,1,2,2,3]))]
    if R.random()<.15: parts=[('+',str(R.randint(0,N)))]+parts
    parts[0]=('+',parts[0][1]); form=R.choice(['wl','wl','rl','wg','rg','wm','call','ret','arg','box','cast','fld']); 
    return R,N,vs,parts,form
def one(seed,bs=()):
    R,N,vs,ps,form=prog(seed); expr=''.join(f' {o} {t}' for o,t in ps)
    # native: every input, every partial sum
    b=f'{S}/p20/n/{seed}'; lp=''; 
    dec='#include <stdio.h>\n#include <signal.h>\n'
    parts='__int128 x = 0; '
    for o,t in ps: parts+=f'{{ __typeof__(1 ? ({t}) : ({t})) q = {t}; __int128 e = (__int128)q; x {o}= e; if (x < mn) mn = x; if (x > mx) mx = x; }} '
    body=parts+'if (x > mf) mf = x; '
    main='int main(void) { __int128 mn = 0, mx = 0, mf = 0; '
    for v,t,k,lo,hi in vs: main+=f'for (int c{v} = 0; c{v} <= {hi-lo}; c{v}++) {{ {t} {v} = ({t})({lit(lo,t)} + c{v}); '
    main+=body+'}'*len(vs)+' printf("%d %d %d", (int)(mn < -1 ? -1 : mn), (int)(mx > 99 ? 99 : mx), (int)(mf > 99 ? 99 : mf)); return 0; }\n'
    open(b+'.c','w').write(dec+main); p=subprocess.run(['clang','-w','-O0','-fsanitize=undefined','-fsanitize-trap=undefined',b+'.c','-o',b],capture_output=True,text=True)
    if p.returncode: return seed,'CC','',p.stderr[:200],[]
    p=subprocess.run([b],capture_output=True,text=True); os.remove(b); os.remove(b+'.c')
    if p.returncode: N=3; bad=True
    else:
        mn,mx,mf=map(int,p.stdout.split()); N=max(mx,mf+1) if R.random()<.45 else mf if mf>=mx else mx
        if R.random()<.08: N+=1
        if N>12: N=R.randint(2,6)
        N=max(N,1); bad=mn<0 or mx>N or mf>=N
    lab='F' if bad else 'T'
    sig=', '.join(f'{t} {v}' for v,t,*_ in vs); ks=', '.join(f'{k} {v}' for v,t,k,*_ in vs); rq=' '.join(f'requires {ck(lo)} <= {v} and {v} <= {ck(hi)};' if t!='unsigned long' or lo else f'requires {v} <= {hi};' for v,t,k,lo,hi in vs)
    H='#include <stdlib.h>\nstruct q { int a; int b; };\nstruct box { int h; struct q v[%d]; int t; };\nstruct q G[%d];\nstruct q mk(void) { struct q s; s.a = 7; s.b = 7; return s; }\nint use(struct q s) { return 1; }\n'%(N,N); I='struct q s; s.a = 7; s.b = 7; '; Z=''.join(f'a[{n}].a = 1; a[{n}].b = 1; ' for n in range(N)); res=''; rt='int'; kt='int32'; en='result == 1'
    if form=='wl': c=I+f'struct q a[{N}]; int b = 1; *(a{expr}) = s; return b;'
    elif form=='rl': c=f'struct q a[{N}]; int b = 1; {Z}struct q z = *(a{expr}); return b;'
    elif form=='wg': c=I+f'*(G{expr}) = s; return 1;'; res=f'owns G[0..{N}];'
    elif form=='rg': c=f'struct q z = *(G{expr}); return 1;'; res=f'views G[0..{N}];'
    elif form=='wm': c=I+f'struct q *a = malloc({N} * sizeof(struct q)); if (a == 0) {{ return 1; }} *(a{expr}) = s; free(a); return 1;'
    elif form=='call': c=f'struct q a[{N}]; int b = 1; struct q *p = a; *(p{expr}) = mk(); return b;'
    elif form=='ret': c=f'return *(G{expr});'; res=f'views G[0..{N}];'; rt='struct q'; kt='struct q'; en='0 == 0'
    elif form=='arg': c=f'return use(*(G{expr}));'; res=f'views G[0..{N}];'
    elif form=='box': c=I+f'struct box a[2]; int b = 1; struct q *p = a[1].v; *(p{expr}) = s; return b;'
    elif form=='cast': c=I+f'int a[{2*N}]; int b = 1; struct q *p = (struct q *)(void *)a; *(p{expr}) = s; return b;'
    elif form=='fld': c=I+f'struct q a[{N}]; int b = 1; (a{expr})->a = 3; return b;'
    src=H+f'{rt} f({sig}) {{ {c} }}\n'; click=f'struct q mk() {{ ensures result.a == 7; }}\nint32 use(struct q s) {{ ensures result == 1; }}\n{kt} f({ks}) {{ {res} {rq} ensures {en}; }}\n'
    if form!='arg': src=src.replace('int use(struct q s) { return 1; }\n',''); click=click.replace('int32 use(struct q s) { ensures result == 1; }\n','')
    if form!='call': src=src.replace('struct q mk(void) { struct q s; s.a = 7; s.b = 7; return s; }\n',''); click=click.replace('struct q mk() { ensures result.a == 7; }\n','')
    if form not in('wg','rg','ret','arg'): src=re.sub(r'struct q G\[\d\];\n','',src)
    out=[]
    for bn in bs:
        d=f'{S}/p20/run/{bn}'; os.makedirs(d,exist_ok=True); f=f'{d}/{lab}{seed}.md'; open(f,'w').write(f'# x\n```c filename=t.c\n{src}```\n```click\nverifying "t.c";\n{click}```\n```expect\npass\n```\n')
        try: p=subprocess.run([f'{S}/bin/click-{bn}','verify',f],capture_output=True,text=True,timeout=60); o=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); out.append(('ok' if p.returncode==0 else 'INT' if 'internal error' in o or 'panicked' in o else 'REF',o))
        except subprocess.TimeoutExpired: out.append(('TIME',''))
    return seed,lab,form,f'{sig} | {rq} | N={N}{expr}',out
if __name__=='__main__':
    lo,hi=map(int,sys.argv[2].split(':')); bs=sys.argv[1].split(',')
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for s,l,f,d,o in ex.map(lambda x:one(x,bs),range(lo,hi)): print(f'{l}{s} {f}',*[x[0] for x in o],'##',d,'##',o[-1][1][:260] if o and o[-1][0]!='ok' else '',flush=True)
