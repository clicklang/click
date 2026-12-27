import random,sys,os,itertools
seed=int(sys.argv[1]); N=int(sys.argv[2]); out=sys.argv[3]; R=random.Random(seed); os.makedirs(out,exist_ok=True)
A=100; P=300; Q=310; FREEX=[A+k for k in range(-1,7)]+[200+k for k in range(-1,7)]+[P,P+1,P+2,Q,Q+1,Q+2,500]
def ev(e,s): return e(s)
for idx in range(N):
    kind=R.choice(['buf','buf','vec'])
    fieldy=R.random()<.3
    two=R.random()<.45
    npc=R.choice([1,1,2,'n']); npq=R.choice([1,2])
    sh=R.choice([0,0,0,1])          # p->d == a + sh
    qb=R.choice(['b','b','a3'])
    # raw ranges: (array, lo expr, hi expr) as strings with python evaluators
    raws=[]
    lo=(str(sh+npc) if npc!='n' else ('n' if sh==0 else 'n + 1'))
    raws+= [('a',lo,'3'),('a','4',R.choice(['5','6']))] if R.random()<.6 else [('a',lo,R.choice(['4','4','3','5','m']))]
    if two: raws.append(('b' if qb=='b' else 'a',str((0 if qb=='b' else 5)+npq),str((0 if qb=='b' else 5)+R.choice([3,4]))))
    elif R.random()<.7: raws.append(('b',R.choice(['0','0','i']),R.choice(['4','3','n','m'])))
    al=R.choice([None,'const','sym','cond','chain','free'])
    xk=R.choice([0,1,2,3]); xa=R.choice(['a','a','b'])
    c0=R.random()<.5 or al=='cond'
    ops=[]
    for _ in range(R.choice([1,1,2])):
        t='p' if not two or R.random()<.6 else 'q'
        ops.append(R.choice([(t,'n',R.choice(['2','3','1','0','n','m'])),(t,'n','n+1'),(t,'d',R.choice(['a','a + 1','a + 2','b','b + 1','x','a + i','y'])),(t,'none','')]))
    if two and R.random()<.3: ops=[('pq','swap','')]
    oc=[c0 and R.random()<.5 for _ in ops]
    def req(s):
        i,n,m,c,x,y,b=(s[k] for k in 'inmcxyb')
        ok=0<=n<=4 and 0<=m<=5
        if al=='const': ok&= x==s[xa]+xk
        if al=='sym': ok&= x==s[xa]+i
        if al=='cond': ok&= (c!=1 or x==s[xa]+xk)
        if al=='chain': ok&= x==y and y==s[xa]+xk
        return ok
    E=dict
    def val(e,s):
        env={k:s[k] for k in ('a','b','x','y','i','n','m')}; return eval(e,{},env)
    creq=['requires 0 <= n; requires n <= 4;','requires 0 <= m; requires m <= 5;','requires 0 <= i; requires i <= 4;']
    if al=='const': creq.append(f'requires x == &{xa}[{xk}];')
    if al=='sym': creq.append(f'requires x == &{xa}[i];')
    if al=='cond': creq.append(f'requires c == 1 implies x == &{xa}[{xk}];')
    if al=='chain': creq.append(f'requires x == y; requires y == &{xa}[{xk}];')
    insts=[]
    for b in (200,A+3,A+2,A+5):
      for i,n,m,c in itertools.product(range(5),range(5),range(6),(0,1)):
        # x and y choices
        ys=[600] if al!='chain' else [ (A if xa=='a' else b)+xk]
        if al in('const','chain'): xs=[(A if xa=='a' else b)+xk]
        elif al=='sym': xs=[(A if xa=='a' else b)+i]
        elif al=='cond' and c==1: xs=[(A if xa=='a' else b)+xk]
        else: xs=[A+1,A+2,A+3,b,b+1,P,P+2,500]
        for x in xs:
          s=dict(a=A,b=b,i=i,n=n,m=m,c=c,x=x,y=ys[0])
          if not req(s): continue
          pd=A+sh; pn=npc if npc!='n' else n
          h=[set([P,P+2])|set(range(pd,pd+pn))]
          qd=(b if qb=='b' else A+5)
          if two: h.append(set([Q,Q+2])|set(range(qd,qd+npq)))
          held=[]
          for (ar,l,hh) in raws:
              l2,h2=val(l,s),val(hh,s)
              if l2>h2: break
              held.append(set(range(s[ar]+l2,s[ar]+h2)))
          else:
              allc=h+held; tot=set().union(*allc)
              if len(tot)!=sum(map(len,allc)): continue
              st={'pd':pd,'pn':pn,'qd':qd,'qn':npq}
              for (t,w,v),cc in zip(ops,oc):
                  if cc and c!=1: continue
                  if w=='swap': st['pd'],st['qd'],st['pn'],st['qn']=st['qd'],st['pd'],st['qn'],st['pn']
                  elif w=='n': st[t+'n']=st[t+'n']+1 if v=='n+1' else val(v,s)
                  elif w=='d': st[t+'d']=val(v,s)
              s.update(st); s['opd']=pd; s['opn']=pn; s['oqd']=qd; s['oqn']=npq
              bp=set([P,P+2])|set(range(s['pd'],s['pd']+s['pn'])); bq=set([Q,Q+2])|set(range(s['qd'],s['qd']+s['qn']))
              if not bp<=tot or (two and not bq<=tot) or (two and bp&bq): s['bad']=1
              s['fp']={'p':bp,'q':bq}; insts.append(s)
    if len(insts)<3 : continue
    if sum('bad' in s for s in insts)>0 and R.random()<.8: continue
    # source
    def sv(v): return v
    body=[]; pr=[]
    fld=lambda t:'n' 
    def opc(o):
        t,w,v=o
        if w=='swap': return 'swp(p, q);'
        if w=='none': return f'{t}->n = {t}->n;'
        return f'{t}->{w} = {t}->n + 1;' if v=='n+1' else f'{t}->{w} = {v};'
    nm={'p':'u' ,'q':'w'}
    X=lambda t:(nm[t] if fieldy else f'buf({t})')
    style=R.choice(['with','with','with','unfold'])
    def scope(o,inner):
        ts=['p','q'] if o[0]=='pq' else [o[0]]
        if style=='with' or fieldy and False:
            for t in reversed(ts): inner=f'with ({X(t)}) {{ {inner} }}'
            return inner
        return ' '.join(f'unfold({X(t)});' for t in ts)+' '+inner+' '+' '.join((f'let {nm[t]} = fold(buf({t}), {{ k: 7 }});' if fieldy else f'fold(buf({t}));') for t in reversed(ts))
    for o,cc in zip(ops,oc):
        if cc: body.append(f'if (c == 1) {{ {opc(o)} }}'); pr.append(f'branch {{ true => {{ {scope(o,"step();")} }} false => {{ }} }}')
        else: body.append(opc(o)); pr.append(scope(o,'step();'))
    D='resource buf(p: struct s*) { '+('field k: int32; ' if fieldy else '')+'owns *p; owns p->d[0..p->n]; '+('fact k == 7; ' if fieldy else '')+'}\n'
    SW='extern void swp(struct s* p, struct s* q) { owns *p; owns *q; ensures p->d == old(q->d); ensures q->d == old(p->d); ensures p->n == old(q->n); ensures q->n == old(p->n); }\n'
    par='struct s* p, struct s* q, int32* a, int32* b, int32* x, int32* y, int32 i, int32 n, int32 m, int32 c'
    c_='struct s { int *d; int n; };\nvoid swp(struct s *p, struct s *q);\nvoid f(struct s *p, struct s *q, int *a, int *b, int *x, int *y, int i, int n, int m, int c) { '+' '.join(body)+' }\n'
    dd=lambda t:(f'u.d' if 0 else f'{t}->d')
    con=' '.join(creq)+' requires aligned(p, 8); requires aligned(q, 8); '
    con+=f'owns {"u: " if fieldy else ""}buf(p); requires p->d == '+(f'a + {sh}' if sh else 'a')+f'; requires p->n == {npc}; '
    if two: con+=f'owns {"w: " if fieldy else ""}buf(q); requires q->d == '+('b' if qb=='b' else 'a + 5')+f'; requires q->n == {npq}; '
    for ar,l,h in raws: con+=f'requires {l} <= {h}; consumes {ar}[{l}..{h}]; '
    # claims
    cl=[]
    ex=[(f'{ar}[{k}]',(lambda s,ar=ar,k=k:[s[ar]+val(k,s)])) for ar in 'ab' for k in ('0','1','2','3','4','i','n','m','i + 1','n + 1')]
    ex+=[('*x',lambda s:[s['x']]),('x[1]',lambda s:[s['x']+1]),('*y',lambda s:[s['y']])]
    for t in ('p','q') if two else ('p',):
        ex+=[(f'{t}->d[0]',lambda s,t=t:[s[t+'d']]),(f'{t}->d[{t}->n]',lambda s,t=t:[s[t+'d']+s[t+'n']]),(f'{t}->d[1]',lambda s,t=t:[s[t+'d']+1]),(f'old({t}->d)[0]',lambda s,t=t:[s['o'+t+'d']]),(f'old({t}->d)[old({t}->n)]',lambda s,t=t:[s['o'+t+'d']+s['o'+t+'n']]),(f'old({t}->d)[1]',lambda s,t=t:[s['o'+t+'d']+1])]
    ex+=[('a[1..3]',lambda s:[A+1,A+2]),('b[1..3]',lambda s:[s['b']+1,s['b']+2]),('a[n..4]',lambda s:list(range(A+s['n'],A+4))),('a[i..i + 1]',lambda s:[A+s['i']]),('b[i..3]',lambda s:list(range(s['b']+s['i'],s['b']+3)))]
    R.shuffle(ex)
    for j,(e,fn) in enumerate(ex[:12]):
        t='q' if two and R.random()<.4 else 'p'
        good=[s for s in insts if 'bad' not in s]
        false=any(set(fn(s))&s['fp'][t] for s in good)
        nm_=f'{"F" if false else "T"}_{seed}_{idx}_{j}'
        open(f'{out}/{nm_}.c','w').write(c_)
        open(f'{out}/{nm_}.click','w').write(f'verifying "{nm_}.c";\n'+D+SW+f'void f({par}) {{ {con}ensures separate({X(t)}, memory({e})); }} by {{ '+' '.join(pr)+' step_until(function.exit); close(); }\n')
    nm_=f'B_{seed}_{idx}'
    open(f'{out}/{nm_}.c','w').write(c_)
    open(f'{out}/{nm_}.click','w').write(f'verifying "{nm_}.c";\n'+D+SW+f'void f({par}) {{ {con}ensures 0 == 0; }} by {{ '+' '.join(pr)+' step_until(function.exit); close(); }\n')
