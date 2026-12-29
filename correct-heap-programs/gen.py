"""random callers; every program is correct by construction: M tracks which block each pointer names"""
import sys,random,copy; sys.path.insert(0,'.')
from lib import *
class M:                      # model of one path
    def __init__(s): s.ob={}; s.ptr={}; s.loose=set(); s.raw=set(); s.cell={}
def gen(seed,f,cs,nops,two,br):
    if f.opt==2 and cs=="c": cs="b"
    R=random.Random(seed); used=set(); m=M()
    m.ob['a']='A'
    if two: m.ob['b']='B'
    m.ptr={'q':'Q','r':'R'}; m.loose={'Q','R'}
    params=['q','r']; loc=['s','t']
    ops=[]     # (C, kind, args)
    def live(m): return {x for x in m.ptr if m.ptr[x] in m.loose or m.ptr[x] in m.ob.values()}
    def choose(m,nobr=False):
        c=[]
        full=[o for o in m.ob if o not in m.raw and m.ob[o]]; ob=[o for o in m.ob if o not in m.raw]
        lp=[x for x in m.ptr if m.ptr[x] in m.loose]
        for o in full:
            for x in loc: c+=[('rd',o,x)]*2+[('get',o,x)]
            c+=[('look',o)]*2+[('put',o),('sval',o)]
            for x in lp:
                c+=[('set',o,x)]*3
                for y in loc: c+=[('xch',o,x,y)]
            if f.opt in(1,2):
                c+=[('reset',o)]
                for y in loc: c+=[('take',o,y)]
            c+=[('drop',o)]
        for o in ob:
            if o not in full:
                for x in lp: c+=[('set',o,x)]*3
                c+=[('look',o)]
        if len(full)==2: c+=[('swap','a','b')]*4
        for x in lp:
            c+=[('free',x),('wr',x),('fin',x),('tidy',x),('val',x)]+[('tidyk',o,x) for o in m.raw]*2+[('puto',o,x) for o in m.raw]*3
            for y in lp:
                if m.ptr[y]!=m.ptr[x]:
                    c+=[('pick',x,y,z) for z in loc]
        for o in m.raw:
            if m.cell.get(o): c+=[('ccmp',o)]*3
            c+=[('kk',o)]
        L=[x for x in live(m)]
        for x in sorted(L): c+=[('cmp',x)]*2
        c+=[('cell',)]
        return R.choice(c)
    def eff(m,op):
        k=op[0]
        if k in('rd','get'): m.ptr[op[2]]=m.ob[op[1]]
        elif k=='set': m.ob[op[1]]=m.ptr[op[2]]; m.loose.discard(m.ptr[op[2]])
        elif k=='xch': old=m.ob[op[1]]; m.ob[op[1]]=m.ptr[op[2]]; m.loose.discard(m.ptr[op[2]]); m.loose.add(old); m.ptr[op[3]]=old
        elif k=='take': m.loose.add(m.ob[op[1]]); m.ptr[op[2]]=m.ob[op[1]]; m.ob[op[1]]=None
        elif k=='reset': m.ob[op[1]]=None
        elif k=='drop': m.ob[op[1]]=None; m.raw.add(op[1])
        elif k=='swap': m.ob['a'],m.ob['b']=m.ob['b'],m.ob['a']
        elif k in('free','fin','tidy'): m.loose.discard(m.ptr[op[1]])
        elif k=='tidyk': m.loose.discard(m.ptr[op[2]])
        elif k=='pick': m.loose.discard(m.ptr[op[1]]); m.ptr[op[3]]=m.ptr[op[2]]
        elif k=='puto': m.cell[op[1]]=m.ptr[op[2]]
        for o in list(m.cell):
            if m.cell[o] not in m.loose and m.cell[o] not in m.ob.values(): del m.cell[o]
    CALL={'fin':'fin({1});','tidy':'u = tidy(z, {1});','tidyk':'u = tidyk({1}, {2});','pick':'{3} = pick({1}, {2});','puto':'puto({1}, {2});','val':'u = val({1});','get':'{2} = get({1});','look':'u = look({1});','put':'put({1}, 7);','set':'set({1}, {2});','xch':'{3} = xch({1}, {2});','reset':'reset({1});','take':'{2} = take({1});','drop':'drop({1});','swap':'swap({1}, {2});'}
    C=dict(CALL,rd='{2} = {1}->p;',sval='u = {1}->p->v;',free='free({1});',wr='{1}->v = 3;',cmp='u = {1} == 0;',cell='*z = 5;',ccmp='u = {1}->p == 0;',kk='u = {1}->k;')
    def pc(op): return C[op[0]].format(*op)
    H={'a':'ha','b':'hb'}
    def pp(op,at,m,k):
        """proof of op at statement selector `at`, then k()"""
        kd=op[0]; go=f'step_until({at}.entry); '
        if kd in('rd','sval'):
            o=op[1]; return go+f.opk(H[o],o,lambda s:'step(); '+f.ref(H[o],o,'p')+' '+k())
        if kd in CALL:
            used.add(kd); go=f'step_until({at}.call({kd}, 0).entry); '
            if kd in('look','put','get'): return go+f'step({kd}, {{ h: {H[op[1]]} }}); '+k()
            if kd in('fin','tidy'): return go+fb(op[1])+f'step({kd}, {{ h: b{op[1]} }}); '+k()
            if kd=='tidyk': return go+fb(op[2])+f'step({kd}, {{ h: b{op[2]} }}); '+k()
            if kd=='val': return go+fb(op[1])+f'step(val, {{ h: b{op[1]} }}); '+ub(op[1])+k()
            if kd=='pick': return go+fb(op[1])+fb(op[2])+f'let {{ g: b{op[2]} }} = step(pick, {{ h: b{op[1]}, e: b{op[2]} }}); '+ub(op[2])+k()
            if kd=='puto': return go+'step(); '+k()
            if kd=='drop': return go+f'step(drop, {{ h: {H[op[1]]} }}); '+k()
            if kd=='swap': return go+'let { g: ha, d: hb } = step(swap, { h: ha, e: hb }); '+k()
            return go+f'let {{ g: {H[op[1]]} }} = step({kd}, {{ h: {H[op[1]]} }}); '+k()
        return k()
    # program: nops ops, an optional if in the middle, then cleanup making both paths end alike
    pre=[]
    for _ in range(nops):
        op=choose(m); pre.append(op); eff(m,op)
    arms=None
    if br:
        arms=[]
        for _ in 'te':
            mm=copy.deepcopy(m); l=[]
            for _ in range(R.randint(0 if arms else 1,2)):
                op=choose(mm); l.append(op); eff(mm,op)
            arms.append((l,mm))
    def tail(m,want):
        """bring path to the common end: objects dropped iff in want, all loose blocks freed"""
        l=[]
        for o in m.ob:
            if o in want and o not in m.raw:
                if m.ob[o] or f.opt!=0: l.append(('drop',o)); 
        by={}
        for b in sorted(m.loose): by[b]=next(x for x in sorted(m.ptr) if m.ptr[x]==b) if any(m.ptr[x]==b for x in m.ptr) else None
        if None in by.values(): return None
        return [('free',by[b]) for b in sorted(m.loose)]+l
    ends=[a[1] for a in arms] if arms else [m]
    want=set().union(*(e.raw for e in ends))
    ts=[tail(e,want) for e in ends]
    if None in ts: return None
    decl='int u = 0; struct n *s = 0; struct n *t = 0;'; base=3
    body=[pc(o) for o in pre]
    chk='close();'
    if arms:
        A=[l+t for (l,_),t in zip(arms,ts)]
        body.append('if (c) { '+' '.join(map(pc,A[0]))+' }'+(' else { '+' '.join(map(pc,A[1]))+' }' if A[1] else ''))
    else: pre=pre+ts[0]; body=[pc(o) for o in pre]
    fin='step_until(function.exit); close();'
    def chain(l,sel,i,k):
        if i==len(l): return k()
        return pp(l[i],sel(i),None,lambda:chain(l,sel,i+1,k))
    if arms:
        n=base+len(pre)
        def sp():
            t=chain(A[0],lambda i:f'statement({n}).statement({i})',0,lambda:fin)
            e=chain(A[1],lambda i:f'statement({n}).statement({len(A[0])+i})',0,lambda:fin)
            return f'if c == 0 {{ {e} }} else {{ {t} }}'
        pf=chain(pre,lambda i:f'statement({base+i})',0,sp)
    else: pf=chain(pre,lambda i:f'statement({base+i})',0,lambda:fin)
    own=' produces allocation({0}, sizeof(struct o));' if f.name=='own' else ''
    need={0:'',1:'requires {0}->p != 0;' if cs!='f' else '',2:'requires {0}->p != 0;',3:'requires {0}->k != 0;'}[f.opt]
    sg=[];con=[]
    for o in m.ob:
        con.append((f.req.replace('o !=',o+' !=')+need).format(o)+(f' consumes {H[o]}: held({o}); produces *{o};'+own.format(o) if o in want else f' owns {H[o]}: held({o});')+(f' requires {H[o]}.q != 0;' if f.opt==1 and cs=='f' else ''))
    for x in params: con.append(f'requires {x} != 0;'+f' consumes *{x}; consumes allocation({x}, 8);')
    con.append('owns *z; ensures 0 == 0;')
    T=['struct o *'+o for o in m.ob]+['struct n *q','struct n *r','int *z','int c']
    K=['struct o* '+o for o in m.ob]+['struct n* q','struct n* r','int32* z','int32 c']
    hs=[callee(f,n,cs) for n in NAMES if n in used]+[EX[n] for n in EX if n in used]
    c=CS+'\n'.join(h[0] for h in hs)+f'\nint f({", ".join(T)}) {{ {decl} {" ".join(body)} return u; }}'
    k=f.res+'\n'+BLK+'\n'.join(h[1] for h in hs)+f'\nint32 f({", ".join(K)}) {{ {" ".join(con)} }} by {{ {pf} }}'
    return c,k
