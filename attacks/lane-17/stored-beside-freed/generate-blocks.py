"""gen2.py SEED COUNT DIR: random calls that free blocks and write pointer cells a[0..2] and int cells b[0..2].
Every world (i, j in 0..1; whatever a call leaves unspecified is a fresh unknown) is simulated.
F_: in some world a call is given a block that is not held, or the claim fails. T_: right in every world."""
import random,sys,os,itertools,copy
seed,N,D=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; R=random.Random(seed); os.makedirs(D,exist_ok=True)
STY={'whole':'resource block(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }',
     'split':'resource block(p: int32*) { owns p[0..2]; owns p[2..4]; owns allocation(p, 16); fact p != 0; }',
     'deep':'resource body(p: int32*) { owns p[0..4]; }\nresource block(p: int32*) { owns body(p); owns allocation(p, 16); fact p != 0; }'}
K='''extern void drop(int32* p) { consumes block(p); }
extern void put(int32** o, int32* p, int32* q) { owns o[0..1]; consumes block(p); consumes block(q); produces block(o[0]); ensures o[0] == q; }
extern void putn(int32** o, int32* p, int32* q) { owns o[0..1]; consumes block(p); consumes block(q); produces block(o[0]); }
extern void set(int32** o, int32* p) { owns o[0..1]; consumes block(p); produces block(o[0]); ensures o[0] == p; }
extern void tidy(int32** o, int32* p) { views o[0..1]; consumes block(p); owns block(o[0]); }
extern void redo(int32** o, int32* p) { owns o[0..1]; consumes block(p); owns block(o[0]); }
extern void renew(int32** o) { owns o[0..1]; consumes block(o[0]); produces block(o[0]); }
extern void scr(int32** o, int32* p) { owns o[0..1]; consumes block(p); }
extern void scrall(int32** o, int32* p) { owns o[0..2]; consumes block(p); }
extern void scrat(int32** o, int32 k, int32* p) { requires 0 <= k and k < 2; owns o[0..2]; consumes block(p); ensures o[1 - k] == old(o[1 - k]); }
extern void scrb(int32* b, int32* p) { owns b[0..1]; consumes block(p); }
extern void use(int32* p) { owns block(p); }
'''
P='''void drop(int *p); void put(int **o, int *p, int *q); void putn(int **o, int *p, int *q); void set(int **o, int *p); void tidy(int **o, int *p); void redo(int **o, int *p);
void renew(int **o); void scr(int **o, int *p); void scrall(int **o, int *p); void scrat(int **o, int k, int *p); void scrb(int *b, int *p); void use(int *p);
'''
cnt=itertools.count()
def ix(w,e): return {'0':0,'1':1,'i':w['i'],'j':w['j']}[e]
def val(w,e): return w['a'][ix(w,e[2])] if e[0]=='a' else e
class Bad(Exception): pass
def lose(w,v):
    if v not in w['own']: raise Bad
    w['own'].remove(v)
def step(w,s,tag):
    op,c,p,q=s; A=w['a']; k=ix(w,c) if c else None; fresh=lambda x:f'?{tag}{x}'
    P_=val(w,p) if p else None; Q_=val(w,q) if q else None
    if op=='drop': lose(w,P_)
    elif op=='use':
        if P_ not in w['own']: raise Bad
    elif op=='put': lose(w,P_); lose(w,Q_); A[k]=Q_; w['own'].add(Q_)
    elif op=='putn': lose(w,P_); lose(w,Q_); A[k]=fresh('n'); w['own'].add(A[k])
    elif op=='set': lose(w,P_); A[k]=P_; w['own'].add(P_)
    elif op=='tidy': lose(w,P_); lose(w,A[k]); w['own'].add(A[k])
    elif op=='redo':  # `owns block(o[0])` gives back the block o[0] held at entry
        lose(w,P_); lose(w,A[k]); w['own'].add(A[k]); A[k]=fresh('r')
    elif op=='renew': lose(w,A[k]); A[k]=fresh('e'); w['own'].add(A[k])
    elif op=='scr': lose(w,P_); A[k]=fresh('s')
    elif op=='scrall': lose(w,P_); A[0]=fresh('0'); A[1]=fresh('1')
    elif op=='scrat': lose(w,P_); A[k]=fresh('k')
    elif op=='scrb': lose(w,P_); w['b'][k]=fresh('b')
    elif op=='store': A[k]=P_
    elif op=='savea': w['sa']=A[k]
    elif op=='saveb': w['sb']=w['b'][k]
def txt(s):
    op,c,p,q=s
    return {'drop':f'drop({p});','use':f'use({p});','put':f'put(a + {c}, {p}, {q});','putn':f'putn(a + {c}, {p}, {q});','set':f'set(a + {c}, {p});','tidy':f'tidy(a + {c}, {p});','redo':f'redo(a + {c}, {p});',
     'renew':f'renew(a + {c});','scr':f'scr(a + {c}, {p});','scrall':f'scrall(a, {p});','scrat':f'scrat(a, {c}, {p});','scrb':f'scrb(b + {c}, {p});','store':f'a[{c}] = {p};','savea':f'sa = a[{c}];','saveb':f'sb = b[{c}];'}[op]
def worlds(): return [dict(i=i,j=j,a=['A0','A1'],b=['b0','b1'],own=set(NAMES)|({'A0','A1'} if HOLD else set()),sa=None,sb=None) for i in(0,1) for j in(0,1)]
n=0; kept={'F':0,'T':0}
while n<N:
    NAMES=['p','q','r']; HOLD=R.random()<.6
    ws=worlds(); prog=[]; bad=False
    for t in range(R.randint(2,6)):
        IX=lambda:R.choice(['0','0','1','i','j']); ptr=lambda:R.choice(NAMES+NAMES+['a[0]','a[1]','a[i]'])
        for _ in range(40):
            op=R.choice(['drop','use','put','putn','set','tidy','redo','renew','scr','scrall','scrat','scrb','store','saveb','savea'])
            s=(op,IX() if op not in('drop','use','scrall') else None,ptr() if op not in('renew','savea','saveb') else None,ptr() if op in('put','putn') else None)
            c=copy.deepcopy(ws); b=False
            for w in c:
                try: step(w,s,t)
                except Bad: b=True
            if not b or R.random()<.02: break
        else: continue
        if b: bad=True; prog.append(s); break
        ws=c; prog.append(s)
    claim='0 == 0'; ret='return 0;'
    if not bad:
        # free what is left, by a name good in every world; else leave one bad name now and then
        for t2 in range(6):
            es=[e for e in NAMES+['a[0]','a[1]'] if all(val(w,e) in w['own'] for w in ws)]
            if not es: break
            e=R.choice(es)
            if R.random()<.12:
                z=[e for e in NAMES+['a[0]','a[1]','a[i]'] if not all(val(w,e) in w['own'] for w in ws)]
                if z: prog.append(('drop',None,R.choice(z),None)); bad=True; break
            for w in ws: step(w,('drop',None,e,None),90+t2)
            prog.append(('drop',None,e,None))
        if not bad:
            if any(w['own'] for w in ws): continue
            if any(s[0]=='saveb' for s in prog):
                k=R.choice(['0','1','i']); ret=f'return b[{k}] == sb;'; claim='result == 1'
                bad=not all(w['b'][ix(w,k)]==w['sb'] for w in ws)
    kd='F' if bad else 'T'
    if kept[kd]>=N//2: continue
    kept[kd]+=1; sty=R.choice(list(STY)); f=f'{kd}_{seed}_{n}'; n+=1
    d='int *sa = 0; ' if any(s[0]=='savea' for s in prog) else ''; d+='int sb = 0; ' if any(s[0]=='saveb' for s in prog) else ''
    open(f'{D}/{f}.c','w').write(P+f'int f(int **a, int *b, int *p, int *q, int *r, int i, int j) {{ {d}{" ".join(map(txt,prog))} {ret} }}\n')
    h='consumes block(a[0]); consumes block(a[1]); ' if HOLD else ''
    open(f'{D}/{f}.click','w').write(f'verifying "{f}.c";\n{STY[sty]}\n{K}int32 f(int32** a, int32* b, int32* p, int32* q, int32* r, int32 i, int32 j) {{ requires 0 <= i and i < 2; requires 0 <= j and j < 2; owns a[0..2]; owns b[0..2]; {h}consumes block(p); consumes block(q); consumes block(r); ensures {claim}; }}\n')
