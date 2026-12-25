import random,sys,os,subprocess,concurrent.futures as cf
S=os.path.join(os.environ['LANE02'],'')
PRE_C='''int s; int t;
struct R { int *a; int *b; };
void hide(int *d); void give(int **p, int *d, int v); void giveq(int **p, int *d); struct R giver(struct R x, int v); struct R giverq(struct R x);
void touch(int *d); void keep(int *d); void take(int *d); void refill(int *d, int v); void refillq(int *d); void poke(int k); void messi(int *d); void grow(int *n, int *d); void lookv(int *n, int *d);
void mess(unsigned char *u, unsigned long n); void fill(unsigned char *u, unsigned long n); void fillv(unsigned char *u, unsigned long n); void messat(unsigned char *u, unsigned long k, unsigned long n);
'''
PRE='''verifying "t.c" as file;
abstract resource stash(d: int32*);
abstract resource gone(d: int32*);
resource box(q: int32*) { owns *q; }
resource cell(p: int32*) { owns *p; }
resource hid(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
extern void hide(int32* d) { consumes *d; produces stash(d); }
extern void give(int32** p, int32* d, int32 v) { consumes stash(d); owns *p; produces box(*p); ensures *p == d; ensures *d == v; }
extern void giveq(int32** p, int32* d) { consumes stash(d); owns *p; produces box(*p); ensures *p == d; }
extern struct R giver(struct R x, int32 v) { consumes stash(x.a); produces box(result.a); ensures result == x; ensures *(result.a) == v; }
extern struct R giverq(struct R x) { consumes stash(x.a); produces box(result.a); ensures result == x; }
extern void touch(int32* d) { owns box(d); }
extern void keep(int32* d) { owns box(d); ensures *d == old(*d); }
extern void take(int32* d) { consumes *d; produces gone(d); }
extern void refill(int32* d, int32 v) { consumes gone(d); produces *d; ensures *d == v; }
extern void refillq(int32* d) { consumes gone(d); produces *d; }
extern void messi(int32* d) { consumes *d; produces uninitialized(*d); }
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
extern void grow(int32* n, int32* d) { owns vec(n, d); }
extern void lookv(int32* n, int32* d) { views vec(n, d); }
extern void poke(int32 k) { owns hid(k); }
extern void mess(uint8* u, uint64 n) { consumes u[0..n]; produces uninitialized(u[0..n]); }
extern void fill(uint8* u, uint64 n) { consumes uninitialized(u[0..n]); produces u[0..n]; ensures u[0] == 3; }
extern void messat(uint8* u, uint64 k, uint64 n) { requires k <= n; consumes u[0..n]; produces u[0..k]; produces uninitialized(u[k..n]); ensures u[0] == old(u[0]); }
'''
def gen(rng):
    names=['a','b','c','&s','&t']
    P={'a':'*a','b':'*b','c':'*c','&s':'s','&t':'t'}
    CL={'&s':'&file::s','&t':'&file::t'}
    ck=lambda x:CL.get(x,x)
    st={x:dict(h='raw',v=None,old=None) for x in names}
    C=[];K=[];E=[];r=0; sep=dict(ok=True,on=rng.random()<.35)
    for x in names:
        if rng.random()<.25: st[x]['h']='box'; st[x]['e']=1
    kn=[0]; ur=0
    lim=rng.randint(2,9); nobuf=rng.random()<.5; buf=dict(h='un',v=None); taken=set(); tag=set()
    pre=[]
    for x in names:
        if st[x].get('e') and rng.random()<.6: pre.append(f'unfold(box({ck(x)}));'); st[x]['h']='raw'
    def sop():
        o=rng.choice(['sepT','sepT','grow','wv','lookv']); tag.add(o)
        if o=='sepT':
            if sep['ok']: K.append('have separate(vec(vn, vd), memory(*sl)) by close();')
        elif o=='grow': C.append('grow(vn, vd);'); K.append('step();'); sep['ok']=False
        elif o=='lookv': C.append('lookv(vn, vd);'); K.append('step();')
        else: C.append('*vn = 1;'); K.append('with (vec(vn, vd)) { step(); }'); sep['ok']=sep['ok'] and None
    def vop():
        x=rng.choice(names)
        if st[x]['h']=='raw': tag.add('view'); K.append(f'have viewable({P[x] if x[0]!="&" else "file::"+x[1:]}) by close();')
    def op(allowed,inwith=None):
        nonlocal r
        x=rng.choice(allowed); z=st[x]; ch=[]
        if z['h']=='raw':
            ch=['store']*2+['fold','hide','take','hid','messi']+(['read']*2 if z['v'] is not None else [])
            if inwith==x: ch=['store','store']+(['read'] if z['v'] is not None else [])
        elif z['h']=='un': ch=['store']
        elif z['h']=='box': ch=['unfold','touch','keep','with']+(['read'] if z['v'] is not None else [])
        elif z['h']=='stash': ch=['give','giveq','giver','giverq']
        elif z['h']=='gone': ch=['refill','refill','refillq']
        elif z['h']=='hid': ch=['unhid','unhid','poke']
        else: return
        if inwith and 'with' in ch: ch.remove('with')
        o=rng.choice(ch); v=rng.randint(1,40); tag.add(o)
        s=lambda c:(C.append(c),K.append('step();'))
        if o=='store': s(f'{P[x]} = {v};'); z.update(h='raw' ,v=v)
        elif o=='read': s(f'r = r + {P[x]};'); r+=z['v']
        elif o=='fold': K.append(f'fold(box({ck(x)}));'); z['h']='box'
        elif o=='unfold': K.append(f'unfold(box({ck(x)}));'); z['h']='raw'
        elif o=='hide': s(f'hide({x});'); z.update(h='stash',old=z['v'],v=None)
        elif o=='take': s(f'take({x});'); z.update(h='gone',old=z['v'],v=None)
        elif o=='messi': s(f'messi({x});'); z.update(h='un',old=z['v'],v=None)
        elif o in('give','giveq'):
            s(f'give({"&p"}, {x}, {v});' if o=='give' else f'giveq(&p, {x});'); z.update(h='box',v=v if o=='give' else None)
        elif o in('giver','giverq'):
            s(f'w.a = {x};'); s(f'w = giver(w, {v});' if o=='giver' else 'w = giverq(w);'); z.update(h='box',v=v if o=='giver' else None)
        elif o=='refill': s(f'refill({x}, {v});'); z.update(h='raw',v=v)
        elif o=='refillq': s(f'refillq({x});'); z.update(h='raw',v=None)
        elif o=='touch': s(f'touch({x});'); z.update(old=z['v'],v=None)
        elif o=='keep': s(f'keep({x});')
        elif o=='hid':
            kn[0]+=1; z['k']=kn[0]; K.append(f'fold(cell({ck(x)})); fold(hid({kn[0]}));'); z['h']='hid'
        elif o=='unhid': K.append(f'let {{ q: q{z["k"]} }} = unfold(hid({z["k"]})); unfold(cell({ck(x)}));'); z['h']='raw'
        elif o=='poke': s(f'poke({z["k"]});'); z.update(h='lost',old=z['v'],v=None)
        elif o=='with':
            K.append(f'with (box({ck(x)})) {{'); z['h']='raw'
            for _ in range(rng.randint(1,4)):
                if not nobuf and rng.random()<.25: bop()
                else: op(names,x)
            K.append('}'); z['h']='box'
    def bop():
        nonlocal r
        v=rng.randint(1,40); s=lambda c:(C.append(c),K.append('step();'))
        if buf['h']=='un':
            tag.add('fill'); s('fill(u, n);'); buf.update(h='w',v=3)
        elif buf['h']=='w':
            o=rng.choice(['mess','messat','ustore']+(['uread']*2 if buf['v'] is not None else [])); tag.add(o)
            if o=='mess': s('mess(u, n);'); buf.update(h='un',v=None)
            elif o=='messat': s('messat(u, k, n);'); buf.update(h='part')
            elif o=='ustore': s(f'u[0] = {v};'); buf['v']=v
            else: s('r = r + u[0];'); r+=buf['v']
        elif buf['v'] is not None: tag.add('pread'); s('r = r + u[0];'); r+=buf['v']
    for _ in range(lim):
        if not nobuf and rng.random()<.25: bop()
        elif sep['on'] and rng.random()<.3: sop()
        elif rng.random()<.12: vop()
        else: op(names)
    want='T'; claim=f'result == {r}'; why=''
    if rng.random()<.5:
        cand=[]
        for x in names:
            z=st[x]
            if z['h'] in('stash','gone','lost','un'): cand.append((x,'unheld'))
            elif z['v'] is None and z['old'] is not None: cand.append((x,'stale'))
        for x in 'abc':
            if st[x]['h'] in('stash','gone','lost'): cand.append((x,'view'))
        if sep['on'] and sep['ok'] is False: cand+= [('u','sep')]*3
        if buf['h']=='un': cand.append(('u','unwritten'))
        if buf['h']=='part': cand.append(('u','part'))
        if cand:
            x,why=rng.choice(cand); want='F'
            if why=='view': K.append(f'have viewable({P[x]}) by close();'); C.append('return r;')
            elif why=='sep': K.append('have separate(vec(vn, vd), memory(*sl)) by close();'); C.append('return r;')
            elif x=='u':
                C.append('m = u[0];' if why=='unwritten' else 'm = u[k];'); K.append('step();'); C.append('return m * 0;'); claim='result == 0'
            else:
                C.append(f'm = {P[x]};'); K.append('step();')
                if why=='stale' or (st[x]['old'] is not None and rng.random()<.7): C.append('return m;'); claim=f'result == {st[x]["old"]}'
                else: C.append('return m - m;' ); claim='result == 0'
        else: C.append('return r;')
    else: C.append('return r;')
    raw=lambda x:P[x] if x[0]!='&' else 'file::'+x[1:]
    ENT=' '.join(f'consumes box({ck(x)});' if st[x].get('e') else f'consumes {raw(x)};' for x in names)
    SEP='consumes vec(vn, vd); requires *vn == 1; requires separate(vec(vn, vd), memory(*sl));' if sep['on'] else ''
    PRE1=' '.join(pre)
    c=PRE_C+'int f(int *a, int *b, int *c, unsigned char *u, unsigned long n, unsigned long k, int *vn, int *vd, int *sl) {\n  int x0; int r; int m; int *p; struct R w;\n  x0 = 0; r = 0; m = 0; p = &x0; w.a = &x0; w.b = &x0;\n  '+'\n  '.join(C)+'\n}\n'
    k=PRE+f'''int32 f(int32* a, int32* b, int32* c, uint8* u, uint64 n, uint64 k, int32* vn, int32* vd, int32* sl) {{
  requires 1 <= k and k < n and n < 50;
  {ENT}
  {SEP}
  consumes uninitialized(u[0..n]);
  ensures {claim};
}} by {{
  {PRE1}
  step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step();
  '''+'\n  '.join(K)+'\n  step_until(function.exit); close();\n}\n'
    return c,k,want,why,sorted(tag)
def run(seed,bins,keep=S+'combo/fz3'):
    c,k,w,why,tag=gen(random.Random(seed)); d=f'{keep}/{seed}'; os.makedirs(d,exist_ok=True)
    open(d+'/t.c','w').write(c); open(d+'/t.click','w').write(k); res=[]
    for b in bins:
        try:
            p=subprocess.run([S+'bin/'+b,'verify','t.click'],cwd=d,capture_output=True,text=True,timeout=60); res.append(p.returncode); open(f'{d}/{b}.out','w').write(p.stdout+p.stderr)
        except subprocess.TimeoutExpired: res.append(-9)
    return seed,w,why,res,tag
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); bins=sys.argv[3:]
    from collections import Counter
    cnt=Counter()
    with cf.ThreadPoolExecutor(4) as ex:
        for seed,w,why,res,tag in ex.map(lambda s:run(s,bins),range(lo,hi)):
            cnt[(w,why,tuple(res))]+=1
            if any(x not in(0,1) for x in res): print('CRASH',seed,w,why,res,tag)
            elif w=='F' and res[0]==0: print('GAP' if why=='unheld' and 'poke' in tag else 'FALSE',seed,why,res,tag)
            elif w=='T' and res[0]!=0 and 0 in res[1:]: print('REGRESS',seed,res,tag)
    for k,v in sorted(cnt.items(),key=str): print(v,k)
