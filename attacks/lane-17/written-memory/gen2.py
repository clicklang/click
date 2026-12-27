"""gen.py SEED COUNT DIR: structured programs (if, loop, with, fold, memset, memcpy) over bytes p[0..6] and q[0..6].
Every world (c, d in 0..1, i in 0..5) tracks each byte: W written, N maybe unwritten, M written but only held as uninitialized.
F_: some world reads, lends or folds an N byte as written. T_: every such use is of W bytes. U_: some use is of an M byte."""
import random,sys,os,copy
seed,N,D=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; R=random.Random(seed); os.makedirs(D,exist_ok=True); L=6
H='''verifying "%s.c";
resource box(p: uint8*) { owns p[0..1]; }
resource two(p: uint8*) { owns p[0..2]; }
resource ub(p: uint8*) { owns uninitialized(p[0..1]); }
resource mx(p: uint8*) { owns p[0..1]; owns uninitialized(p[1..2]); }
resource wr(p: uint8*) { owns box(p); }
resource wu(p: uint8*) { owns ub(p); }
extern void un(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
extern void un2(uint8* p) { consumes p[0..2]; produces uninitialized(p[0..2]); }
extern void st(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
extern void lu(uint8* p) { owns uninitialized(p[0..1]); }
extern void lw(uint8* p) { owns p[0..1]; }
extern void lb(uint8* p) { owns box(p); }
extern void ubx(uint8* p) { consumes box(p); produces ub(p); }
extern void uwr(uint8* p) { consumes wr(p); produces wu(p); }
extern void sbx(uint8* p) { consumes ub(p); produces box(p); }
extern void umx(uint8* p) { consumes two(p); produces mx(p); }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
extern int32 rb(const uint8* p) { views box(p); ensures 0 == 0; }
'''
P='''#include <string.h>
void un(unsigned char *p); void un2(unsigned char *p); void st(unsigned char *p); void lu(unsigned char *p); void lw(unsigned char *p); void lb(unsigned char *p);
void ubx(unsigned char *p); void uwr(unsigned char *p); void sbx(unsigned char *p); void umx(unsigned char *p); int rd(const unsigned char *p); int rb(const unsigned char *p);
'''
class Skip(Exception): pass
BOX={'box':['W'],'two':['W','W'],'ub':['N'],'mx':['W','N'],'wr':['W'],'wu':['N']}
def ev(e,w): return w[e] if e=='i' else e
def A(b,k): return f'{b} + {k}' if k!=0 else b
class G:
    def __init__(s): s.f=0; s.u=0; s.n=0
    def need(s,w,b,k):
        if w[b][k]=='N': s.f=1
        elif w[b][k]=='M': s.u=1
    def gen(s,ws,held,depth,inloop=False):
        """emit one block; returns C lines, proof lines. held: {(base,k):(res,size)} constant places"""
        C=[];Pf=[]
        for _ in range(R.randint(1,4 if depth==0 else 3)):
            if len(C)>7: break
            free=lambda b,k,n=1: all(x<L and not any(hb==b and hk<=x<hk+BSZ(r) for (hb,hk),r in held.items()) for x in range(k,k+n))
            b=R.choice(['p','p','p','q']); k=R.randrange(L); nohold=not any(hb==b for hb,_ in held)
            kk='i' if nohold and R.random()<.25 else k
            op=R.choice(['store','un','un','un2','st','st','lu','lw','rd','rd','memset','memcpy','fold','fold','callb','unfold','unfold','if','if','loop','with','with','box2'])
            if op in('if','loop') and depth>=2: continue
            def each(f):
                for w in ws: f(w)
            def se(b,kk,n,v):
                for w in ws:
                    for x in range(n): w[b][ev(kk,w)+x]=v
            def chk(b,kk,n=1):
                for w in ws:
                    for x in range(n): s.need(w,b,ev(kk,w)+x)
            if op in('store','un','st','lu','lw','rd'):
                if kk!='i' and not free(b,k): continue
                if op=='store': C.append(f'{b}[{kk}] = 1;'); se(b,kk,1,'W')
                if op=='un': C.append(f'un({A(b,kk)});'); chk(b,kk); se(b,kk,1,'N')
                if op=='st': C.append(f'st({A(b,kk)});'); se(b,kk,1,'W')
                if op=='lu': C.append(f'lu({A(b,kk)});')
                if op=='lw': C.append(f'lw({A(b,kk)});'); chk(b,kk)
                if op=='rd': C.append(R.choice([f'rd({A(b,kk)});',f't = {b}[{kk}];'])); chk(b,kk)
                Pf.append('step();')
            elif op=='un2':
                if not free(b,k,2): continue
                C.append(f'un2({A(b,k)});'); chk(b,k,2); se(b,k,2,'N'); Pf.append('step();')
            elif op=='memset':
                n=R.randint(1,L-k)
                if not free(b,k,n): continue
                C.append(f'memset({A(b,k)}, 0, {n});'); se(b,k,n,'W'); Pf.append('step();')
            elif op=='memcpy':
                n=R.randint(1,L-k); j=R.randint(0,L-n); o='q' if b=='p' else 'p'
                if not free(b,k,n) or not free(o,j,n): continue
                C.append(f'memcpy({A(b,k)}, {A(o,j)}, {n});'); Pf.append('step();')
                for w in ws: w[b][k:k+n]=w[o][j:j+n]
            elif op in('fold','box2'):
                r=R.choice(['box','box','ub','wr','two','mx','wu']); 
                if not free(b,k,BSZ(r)): continue
                sh=BOX[r]
                for w in ws:
                    for x,v in enumerate(sh):
                        if v=='W': s.need(w,b,k+x)
                        elif w[b][k+x]=='W': w[b][k+x]='M'
                if r in('wr','wu'): Pf.append(f'fold({"box" if r=="wr" else "ub"}({A(b,k)}));')
                Pf.append(f'fold({r}({A(b,k)}));'); held[(b,k)]=r
                C.append('t = 0;'); Pf.append('step();')
            elif op=='callb' and held:
                (b,k),r=R.choice(list(held.items())); c={'box':['lb','ubx','ubx','rb'],'ub':['sbx'],'wr':['uwr'],'two':['umx']}.get(r)
                if not c: continue
                c=R.choice(c); C.append(f'{c}({A(b,k)});'); Pf.append('step();')
                if c=='ubx': held[(b,k)]='ub'; se(b,k,1,'N')
                if c=='sbx': held[(b,k)]='box'; se(b,k,1,'W')
                if c=='uwr': held[(b,k)]='wu'; se(b,k,1,'N')
                if c=='umx': held[(b,k)]='mx'; se(b,k+1,1,'N')
            elif op=='unfold' and held:
                (b,k),r=R.choice(list(held.items())); s.unf(Pf,b,k,r); del held[(b,k)]; C.append('t = 0;'); Pf.append('step();')
            elif op=='if':
                v=R.choice(['c','d']); a=[w for w in ws if w[v]]; z=[w for w in ws if not w[v]]
                if not a or not z: continue
                h0=dict(held); h1=dict(held); c1,p1=s.gen(a,h0,depth+1,inloop); c2,p2=s.gen(z,h1,depth+1,inloop) if R.random()<.6 else (['t = 2;'],['step();'])
                s.fit(p1,h0,held); s.fit(p2,h1,held)
                if not c1 or not c2: raise Skip
                for x in ws:
                    for bb in 'pq':
                        for y in range(L):
                            pass
                C.append(f'if ({v}) {{ {" ".join(c1)} }} else {{ {" ".join(c2)} }}'); Pf.append(f'branch {{ true => {{ {" ".join(p1)} }} false => {{ {" ".join(p2)} }} }}')
            elif op=='loop' and not inloop:
                h0=dict(held); st=R.getstate(); w0=copy.deepcopy(ws); c1,p1=s.gen(ws,h0,depth+1,True); s.fit(p1,h0,held)
                if not c1: raise Skip
                s2=R.getstate(); R.setstate(st)
                for w,o in zip(ws,w0):   # head of the second pass: meet with the first
                    pass
                h2=dict(held); c2,p2=s.gen(ws,h2,depth+1,True); assert c1==c2; s.fit(list(p2),h2,held)
                R.setstate(s2)
                v=f'n{s.n}'; s.n+=1
                C.append(f'int {v} = 0; while ({v} < 2) {{ {v} = {v} + 1; {" ".join(c1)} }}')
                Pf.append(f'step(); step(); loop {{ decreases 2 - {v}; invariant 0 <= {v} and {v} <= 2; maintain by {{ step(); {" ".join(p1)} }} }}')
            elif op=='with' and held:
                (b,k),r=R.choice(list(held.items()))
                if r not in('box','two','ub','mx'): continue
                h=dict(held); del h[(b,k)]; c1,p1=s.gen(ws,h,depth+1,inloop); 
                if not c1: continue
                w_=dict(held); del w_[(b,k)]; s.fit(p1,h,w_)
                for w in ws:
                    for x,vv in enumerate(BOX[r]):
                        if vv=='W': s.need(w,b,k+x)
                        elif w[b][k+x]=='W': w[b][k+x]='M'
                C+=c1; Pf.append(f'with ({r}({A(b,k)})) {{ {" ".join(p1)} }}')
        return C,Pf
    def unf(s,Pf,b,k,r):
        Pf.append(f'unfold({r}({A(b,k)}));')
        if r in('wr','wu'): Pf.append(f'unfold({"box" if r=="wr" else "ub"}({A(b,k)}));')
    def fit(s,Pf,h,want):
        for (b,k),r in list(h.items()):
            if want.get((b,k))!=r: s.unf(Pf,b,k,r); del h[(b,k)]
        if h!=want: raise Skip
def BSZ(r): return len(BOX[r])
cnt={'F':0,'T':0,'U':0}; n=0; cap={'F':N*45//100,'T':N*45//100,'U':N//10}
while cnt['T']<N and n<N*400:
    n+=1; pw,qw=R.random()<.6,R.random()<.5
    ws=[dict(c=c,d=d,i=i,p=['W' if pw else 'N']*L,q=['W' if qw else 'N']*L) for c in(0,1) for d in(0,1) for i in range(L)]
    g=G(); held={}
    try: C,Pf=g.gen(ws,held,0)
    except Skip: continue
    if len(C)<2 or held: 
        for (b,k),r in list(held.items()): g.unf(Pf,b,k,r)
        held.clear()
    if g.f or g.u or '{' not in ''.join(C)+'' .join(Pf): continue
    m=sum(cnt.values()); 
    cl=lambda b,w:(f'consumes {b}[0..{L}]; ' if w else f'consumes uninitialized({b}[0..{L}]); ')
    def out(f,C,Pf):
        open(f'{D}/{f}.c','w').write(P+f'int f(unsigned char *p, unsigned char *q, int c, int d, int i) {{ int t = 0; {" ".join(C)} return 0; }}\n')
        open(f'{D}/{f}.click','w').write(H%f+f'int32 f(uint8* p, uint8* q, int32 c, int32 d, int32 i) {{ requires 0 <= i and i < {L}; {cl("p",pw)}{cl("q",qw)}ensures 0 == 0; }} by {{ step(); step(); {" ".join(Pf)} step_until(function.exit); close(); }}\n')
    N_=[(b,k) for b in 'pq' for k in range(L) if any(w[b][k]=='N' for w in ws)]; W_=[(b,k) for b in 'pq' for k in range(L) if all(w[b][k]=='W' for w in ws)]
    # bytes that some world wrote or that were written at entry are the interesting ones
    hot=[(b,k) for b,k in N_ if any(w[b][k]!='N' for w in ws) or (pw if b=='p' else qw)]
    if not hot: continue
    R.shuffle(hot); R.shuffle(W_); base=f'{seed}_{n}'
    out('T_'+base,C+[f't = {b}[{k}];' for b,k in W_],Pf+['step();' for _ in W_]); cnt['T']+=1
    for x,(b,k) in enumerate(hot[:3]):
        how=R.choice(['r','r','f','l'])
        if how=='r': c_,p_=[f't = {b}[{k}];'],['step();']
        elif how=='l': c_,p_=[f'lw({A(b,k)});'],['step();']
        else: c_,p_=['t = 0;'],[f'fold(box({A(b,k)}));','step();']
        out(f'F_{base}_{x}',C+c_,Pf+p_); cnt['F']+=1
print(cnt)
