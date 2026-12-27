import itertools,random
random.seed(5)
D='''resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
resource top(h: struct s**, p: struct s*) { owns *h; owns buf(p); }
'''
H='struct s { int *d; int n; };\n'
OPS={ # name: C, scope kind
'g3':('p->n = 3;','p'),'g1':('p->n = 1;','p'),'g0':('p->n = 0;','p'),
'db':('p->d = b;','p'),'da1':('p->d = a1;','p'),
'hq':('*h = q;','h'),
'qa':('q->d = a;','q'),'q3':('q->n = 3;','q'),'q1':('q->n = 1;','q'),
'w':('p->d[0] = 5;','p'),
}
class St:
    def __init__(s): s.h='p'; s.hh='p'; s.o={'p':['a',0,2],'q':['b',0,2]}
    def do(s,op):
        o=s.o
        if op=='g3':o['p'][2]=3
        if op=='g1':o['p'][2]=1
        if op=='g0':o['p'][2]=0
        if op=='db':o['p'][0:2]=['b',0]
        if op=='da1':o['p'][0:2]=['a',1]
        if op=='hq':s.hh='q'
        if op=='hp':s.h='p'
        if op=='qa':o['q'][0:2]=['a',0]
        if op=='q3':o['q'][2]=3
        if op=='q1':o['q'][2]=1
    def cells(s,x):
        d,i,n=s.o[x]; return {'*'+x}|{f'{d}{k}' for k in range(i,i+n)}
    def top(s): return {'*h'}|s.cells(s.h)
    def ok(s):
        A=s.cells('p');B=s.cells('q'); return not A&B and all(int(c[1:])<3 for c in A|B if c[0]!='*')
def scope(st,k,step):
    if k=='h': return f'with (top(h, p)) {{ {step} }}'
    if st.h==k: return f'with (top(h, p)) {{ with (buf({k})) {{ {step} }} }}'
    return f'with (buf({k})) {{ {step} }}'
seqs=[]
for n in (1,2,3):
    for t in itertools.product(OPS,repeat=n):
        st=St(); good=True
        for op in t:
            b=(st.hh,[list(v) for v in st.o.values()]); st.do(op)
            if not st.ok(): good=False;break
            if op!='w' and b==(st.hh,[list(v) for v in st.o.values()]): good=False;break
        if good: seqs.append(t)
one=[s for s in seqs if len(s)==1]; two=[s for s in seqs if len(s)==2]; three=[s for s in seqs if len(s)==3]
seqs=one+random.sample(two,min(70,len(two)))+random.sample(three,min(60,len(three)))
CL=[('m','a',i) for i in range(3)]+[('m','b',i) for i in range(3)]+[('b','q',0)]
E='step_until(function.exit); close();'
tr=open('truth','w'); k=0
for t in seqs:
    for kind,x,i in (CL if len(t)==1 else random.sample(CL,4)):
      for form in ('ens','have','req') if len(t)==1 else (random.choice(('ens','have','req')),):
        st=St(); pr=''; c=''
        for op in t:
            code,sk=OPS[op]; c+=code+' '; pr+=scope(st,sk,'step();')+' '; st.do(op)
        if kind=='m': X=f'memory({x}[{i}])'; true=f'{x}{i}' not in st.top()
        else: X=f'buf({x})'; true=st.h!=x
        claim=f'separate(top(h, p), {X})'
        e0=St()
        true0=(f'{x}{i}' not in e0.top()) if kind=='m' else e0.h!=x
        if form=='req' and not true0: continue
        oth='q' if st.h=='p' else 'p'
        left={f'{d}{j}' for d in 'ab' for j in range(3)}-st.cells('p')-st.cells('q')
        cin=['buf(q)','a[2..3]','b[2..3]']; cout=[f'buf({oth})']+[f'{z[0]}[{z[1]}..{int(z[1])+1}]' for z in sorted(left)]
        prod=' '.join(['owns '+z+';' for z in cin if z in cout]+['consumes '+z+';' for z in cin if z not in cout]+['produces '+z+';' for z in cout if z not in cin])
        n=f't{k:04d}'; k+=1
        ow='owns top(h, p); requires p->d == a; requires p->n == 2; requires q->d == b; requires q->n == 2; requires a1 == &a[1];'
        rq=f'requires {claim}; ' if form=='req' else ''
        ens='ensures 0 == 0;' if form=='have' else f'ensures {claim};'
        hv=f'have {claim} by close(); ' if form=='have' else ''
        open(n+'.c','w').write(H+f'void f(struct s **h, struct s *p, struct s *q, int *a, int *b, int *a1) {{ {c}}}\n')
        open(n+'.click','w').write(f'verifying "{n}.c";\n{D}void f(struct s** h, struct s* p, struct s* q, int32* a, int32* b, int32* a1) {{ {ow} {rq}{prod} {ens} }} by {{ {pr}{hv}{E} }}\n')
        tr.write(f'{n} {int(true)} {form} {"+".join(t)} {claim.replace(" ","")}\n')
print(k)
