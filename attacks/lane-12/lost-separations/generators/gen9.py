"""Random openings, buffer trades and harmless writes, with claims whose truth
is computed from the buffer each resource holds at the point the claim names."""
import os,random,shutil,sys
d='g9'; shutil.rmtree(d,ignore_errors=True); os.mkdir(d); random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 9)
COUNT=int(sys.argv[2]) if len(sys.argv)>2 else 250
OFF=int(os.environ.get('OFF','0'))
V='struct vec { int *data; int len; int cap; };\n'
R={'plain':('resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }\n',0),
'split':('resource R(p: struct vec*) { owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; }\n',0),
'field':('resource R(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }\n',1),
'nest':('resource In(d: int32*) { owns d[0..4]; }\nresource R(p: struct vec*) { owns *p; owns In(p->data); }\n',0),
'child':('resource In(d: int32*) { field k: int32; owns d[0..4]; }\nresource R(p: struct vec*) { field cap: int32; owns *p; owns i: In(p->data); fact p->cap == cap; fact i.k == cap; }\n',1)}
H='void touch(int *x) { *x = 5; }\n'; HK='void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }\n'
class G:
    def __init__(s,kind):
        s.kind=kind; s.decl,s.inst=R[kind]; s.buf={'n':'d1','m':'d2'}; s.spare='w'; s.c=[]; s.p=[]; s.open=set(); s.pts={'entry':dict(s.buf)}; s.n=0; s.slots=[]; s.t=0
    def ref(s,x): return ({'n':'l1','m':'l2'}[x]) if s.inst else f'R({x})'
    def stmt(s,c): s.c.append(c); s.p.append('step();'); s.n+=1
    def mark(s):
        if not s.open:
            s.slots.append((len(s.p),dict(s.buf),list(s.pts)))
            if random.random()<.35:
                k=f'p{len(s.pts)}'; s.p.append(f'let {k} = statement({s.n}).entry;'); s.pts[k]=dict(s.buf)
    def eq(s,x): s.p.append(f'have {x}->data == {s.buf[x]} by {{ close(); }}')
    def small(s):
        r=random.random()
        if r<.4: s.stmt('*q = 1;')
        elif r<.7: s.stmt('t = 2;')
        else: s.stmt('touch(q);')
    def inside(s,depth):
        for _ in range(random.choice([0,1,1,2,2])):
            x=random.choice(sorted(s.open)); r=random.random()
            if r<.35 and s.kind!='child':
                s.stmt(f'{x}->data = {s.spare};'); s.buf[x],s.spare=s.spare,s.buf[x]
            elif r<.5: s.stmt(f'{x}->len = 0;')
            elif r<.6 and s.kind in('plain','split','field'): s.stmt(f'{x}->data[0] = 4;')
            elif r<.75 and len(s.open)<2: s.block(depth+1)
            elif r<.85 and len(s.open)==2 and s.kind!='child':
                a,b=s.buf['n'],s.buf['m']; s.stmt(f'n->data = {b};'); s.stmt(f'm->data = {a};'); s.buf={'n':b,'m':a}
            else: s.small()
    def block(s,depth=0):
        x=random.choice([y for y in 'nm' if y not in s.open]); r=s.ref(x); s.open.add(x)
        if random.random()<.5:
            s.p.append(f'with ({r}) {{'); s.inside(depth); s.eq(x); s.p.append('}')
        else:
            s.p.append(f'unfold({r});'); s.inside(depth); s.eq(x); s.p.append(f'fold({r});')
        s.open.discard(x)
    def run(s):
        s.stmt('int t = 0;'); s.p.append('step();'); s.n+=OFF; s.mark()
        for _ in range(random.choice([1,2,2,3])):
            (s.block if random.random()<.75 else s.small)(); s.mark()
    def claims(s):
        """yield (slot, text, truth)"""
        for i,(pos,now,pts) in enumerate(s.slots):
            def f(x,P): return {x,(now if P=='now' else s.pts[P])[x]}
            def t(x,P): r=s.ref(x); return r if P=='now' else f'at({"function.entry" if P=="entry" else P}, {r})'
            P=random.choice(['now','now']+pts); Q=random.choice(['now']+pts); x=random.choice('nnm'); y='m' if x=='n' else 'n'
            yield pos,f'separate({t(x,P)}, memory(*z))',f(x,P)<={'n','d1'},'z'
            yield pos,f'contains({t(x,P)}, memory(*c))',f(x,P)>={'n','d1'},'c'
            yield pos,f'separate({t(x,P)}, {t(y,Q)})',not f(x,P)&f(y,Q),'pair'
            yield pos,f'separate(memory(*q), {t(x,P)})',True,'q'
            b=random.choice(['d1','d2','w'])
            yield pos,f'separate({t(x,P)}, memory({b}[0..4]))',b not in f(x,P),'buf'
            yield pos,f'contains({t(x,P)}, memory({b}[0..4]))',b in f(x,P),'cbuf'
            if P!=Q: yield pos,f'contains({t(x,P)}, {t(x,Q)})',f(x,P)>=f(x,Q),'self'
    def write(s,name,claim=None):
        body=list(s.p)
        if claim: body.insert(claim[0],f'have {claim[1]} by {{ close(); }}')
        o=lambda x:('' if not s.inst else {'n':'l1: ','m':'l2: '}[x])+f'R({x})'
        z,c=s.ref('n'),s.ref('n')
        open(f'{d}/{name}.c','w').write(V+H+'void f(struct vec *n, struct vec *m, int *q, int *z, int *c, int *d1, int *d2, int *w) {\n    '+'\n    '.join(s.c)+'\n}\n')
        open(f'{d}/{name}.click','w').write(f'import click::separation;\nverifying "{name}.c";\n{s.decl}{HK}void f(struct vec* n, struct vec* m, int32* q, int32* z, int32* c, int32* d1, int32* d2, int32* w) {{\nowns {o("n")};\nowns {o("m")};\nowns *q;\n{"consumes In(w)" if s.kind=="nest" else "consumes w[0..4]"};\nrequires n->data == d1;\nrequires m->data == d2;\nrequires separate({z}, memory(*z));\nrequires contains({c}, memory(*c));\n}} by {{\n'+'\n'.join(body)+'\nstep_until(function.exit);\nclose();\n}\n')
for k in range(COUNT):
    kind=random.choice(list(R)); g=G(kind); g.run(); b=f'{kind}{k:03d}'; g.write(b+'__base')
    cs=list(g.claims()); random.shuffle(cs); cs.sort(key=lambda c:c[2]); F=[c for c in cs if not c[2]][:4]; T=[c for c in cs if c[2]][:4]
    for i,c in enumerate(F): g.write(f'{b}__F{i}{c[3]}',c)
    for i,c in enumerate(T): g.write(f'{b}__T{i}{c[3]}',c)
