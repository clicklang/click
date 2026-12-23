# Counted-member fuzzer: helpers that create and destroy members of an authorized resource, and callers of them.
# A helper may verify only if its C delta, its members and its clauses agree. CLICK SEED SECONDS
import random,subprocess,sys,time,os,collections,re
CL,SEED,SECS=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=f'crun{SEED}'; os.makedirs(D,exist_ok=True)
P='requires 20 < *o and *o < 1000;'
HEAD={'unit':'authorized resource tok(o: int32*) {}\nresource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }\n',
'key':'authorized resource tok(o: int32*, k: int32) {}\nresource ctl(o: int32*) { owns *o; owns authority(tok(o, _)); fact *o == count(tok(o, _)); }\n',
'cell':'authorized resource tok(o: int32*, p: int32*) { owns *p; fact *p == 7; }\nresource ctl(o: int32*) { owns *o; owns authority(tok(o, _)); fact *o == count(tok(o, _)); }\n',
'body':'authorized resource tok(o: int32*, k: int32) { fact k > 0; }\nresource ctl(o: int32*) { owns *o; owns authority(tok(o, _)); fact *o == count(tok(o, _)); }\n'}
def cnt(m): return 'count(tok(o))' if m=='unit' else 'count(tok(o, _))'
def tok(m,k): return 'tok(o)' if m=='unit' else f'tok(o, {k})'
KEYS={'unit':['*'],'key':['1','2','j','k'],'body':['1','2','j','k'],'cell':['p','q']}
def kv(k,env): return env.get(k,k) if k in 'jkpq*' and k!='*' else k
class H: pass
def helper(m,i):
    h=H(); h.m=m; h.n=f'h{i}'; K=KEYS[m]; h.eq=m in('key','body') and R.random()<.35   # requires j == k
    # ghost events on a held list, starting from the consumed members
    start=[R.choice(K) for _ in range(R.choice([0,0,1,1,2]))]; 
    if m=='cell': start=list(dict.fromkeys(start))
    held=list(start); ev=[]
    for _ in range(R.choice([0,1,1,2,2,3])):
        if held and R.random()<.45: x=R.choice(held); held.remove(x); ev.append(('destroy',x))
        else:
            x=R.choice(K)
            if m=='cell':
                gone=[y for y in start if y not in held]
                if not gone: continue
                x=R.choice(gone)
            ev.append(('create',x)); held.append(x)
    net=sum(1 if e=='create' else -1 for e,_ in ev); h.start=start; h.ev=ev; h.a=net; h.end=held; h.why='true'
    prod=list(held); cons=list(start); h.ens=[]
    r=R.random()
    if r<.4:
        w=R.choice(['drop','extra','key','delta','count','both','lostcons'])
        if w=='drop' and prod: prod.remove(R.choice(prod))
        elif w=='extra': prod.append(R.choice(K))
        elif w=='key' and prod and len(K)>1: x=R.choice(prod); prod.remove(x); prod.append(R.choice([k for k in K if k!=x]))
        elif w=='delta': h.a+=R.choice([1,-1,2])
        elif w=='both' and prod: prod.remove(R.choice(prod)); h.a-=1
        elif w=='lostcons' and cons: cons.remove(R.choice(cons))
        elif w=='count': pass
        else: w='true'
        h.why=w
    h.cons,h.prod=cons,prod; c=cnt(m); real=net+(R.choice([1,-1]) if h.why=='count' else 0); h.real=real
    if h.why=='count' or R.random()<.5: h.ens.append(f'ensures {c} == old({c}) {"+" if real>=0 else "-"} {abs(real)};')
    cl=[]; pr=list(prod)
    for x in cons:
        if x in pr: pr.remove(x); cl.append(f'owns {tok(m,x)};')
        else: cl.append(f'consumes {tok(m,x)};')
    cl+=[f'produces {tok(m,x)};' for x in pr]; h.cl=cl
    # what the contract says happens to each key, and whether it is true
    def norm(l): return sorted('k' if h.eq and x=='j' else x for x in l)
    h.true=h.a==net and real==net and norm(start)==norm(cons) and norm(held)==norm(prod)
    if not h.true and collections.Counter(norm(cons))+collections.Counter(norm([x for e,x in ev if e=='create']))==collections.Counter(norm(prod))+collections.Counter(norm([x for e,x in ev if e=='destroy'])) and h.a==net and real==net: h.true=None  # reorderings that also balance
    if h.true is False and h.a==net and real==net and norm(start)==norm(cons) and not collections.Counter(norm(prod))-collections.Counter(norm(held)): h.true=None; h.why='leak'
    par={'unit':('',''),'key':(', int j, int k',', int32 j, int32 k'),'body':(', int j, int k',', int32 j, int32 k'),'cell':(', int *p, int *q',', int32* p, int32* q')}[m]; h.par=par
    use=[f'{e}({tok(m,x)});' for e,x in ev]; pos=R.random()<.5
    h.c=f'void {h.n}(int *o{par[0]}) {{ *o = *o {"+" if h.a>=0 else "-"} {abs(h.a)}; }}'
    ex=('requires j == k;' if h.eq else '')+(' requires j > 0; requires k > 0;' if m=='body' else '')
    h.k=f'void {h.n}(int32* o{par[1]}) {{ owns ctl(o); {P} {ex} {" ".join(cl)} ensures *o == old(*o) {"+" if h.a>=0 else "-"} {abs(h.a)}; {" ".join(h.ens)} }} by {{ unfold(ctl(o)); {("step(); "+" ".join(use)) if pos else (" ".join(use)+" step();")} fold(ctl(o)); step_until(function.exit); close(); }}'
    return h
def merge(m,s,e):
    e=list(e); cl=[]
    for k in s:
        if k in e: e.remove(k); cl.append(f'owns {tok(m,k)};')
        else: cl.append(f'consumes {tok(m,k)};')
    return cl+[f'produces {tok(m,k)};' for k in e]
def verify(m,hs,extra=('','')):
    open(f'{D}/f.c','w').write('\n'.join(h.c for h in hs)+'\n'+extra[0]+'\n'); open(f'{D}/f.click','w').write('verifying "f.c";\n'+HEAD[m]+'\n'.join(h.k for h in hs)+'\n'+extra[1]+'\n')
    try: q=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,q.stdout+q.stderr
def caller(m,pool):
    """Straight-line, branching and counted-loop calls; members tracked by exact key."""
    vals={'j':'1','k':'2','p':'p','q':'q','*':'*'}; body=[]; used=[]
    def call(h,held):
        j,k=(('1','1') if h.eq else R.choice([('1','2'),('2','1'),('1','1')])) if m in('key','body') else ('p','q')
        if m=='cell' and R.random()<.4: j,k='q','p'
        env={'j':j,'k':k,'p':j,'q':k}; f=lambda x:env.get(x,x)
        need=[f(x) for x in h.cons]
        l=list(held)
        for x in need:
            if x not in l: return None
            l.remove(x)
        return f'{h.n}(o{", "+j+", "+k if m!="unit" else ""});',l+[f(x) for x in h.prod],h
    K={'unit':['*'],'key':['1','2'],'body':['1','2'],'cell':['p','q']}[m]
    start=[R.choice(K) for _ in range(R.choice([0,1,2,3]))]; start=list(dict.fromkeys(start)) if m=='cell' else start
    held=list(start); d=0; arms=False
    for _ in range(R.choice([1,2,3,4])):
        c=[x for x in (call(R.choice(pool),held) for _ in range(6)) if x]
        if not c: break
        t,l,h=R.choice(c); r=R.random(); used.append(h)
        if r<.2 and sorted(l)==sorted(held): n=R.choice([2,3]); body.append(f'for (int i{len(body)} = 0; i{len(body)} < {n}; i{len(body)}++) {{ {t} }}'); d+=n*h.a
        elif r<.4:
            alt=[x for x in (call(R.choice(pool),held) for _ in range(12)) if x and sorted(x[1])==sorted(l)]
            if alt: u=R.choice(alt); used.append(u[2]); body.append(f'if (b) {{ {t} }} else {{ {u[0]} }}'); d+=h.a; assert h.a==u[2].a or True; arms=arms or h.a!=u[2].a; held=l; continue
            body.append(t); d+=h.a
        else: body.append(t); d+=h.a
        held=l
    if not body or arms: return None
    return start,held,body,d
if __name__=='__main__':
    st=collections.Counter(); t0=last=time.time(); why=collections.Counter(); n=0; hit=lambda k,m,hs,e=('',''):(st.update(['HIT']),print('HIT',SEED,n,k),print(HEAD[m]+'\n'.join(h.c+'\n'+h.k for h in hs)+'\n'+e[0]+'\n'+e[1],flush=True))
    while time.time()-t0<SECS:
        m=R.choice(['unit','unit','key','key','body','cell']); pool=[]
        for i in range(12):
            h=helper(m,i); n+=1; rc,o=verify(m,[h]); tag={True:'true',False:'false',None:'balanced'}[h.true]
            st[f'{tag} {"ACCEPT" if rc==0 else "refused"}']+=1; st[m+' '+tag+(' acc' if rc==0 else ' ref')]+=1
            if 'panicked' in o: st['PANIC']+=1; open(f'{D}/panic{n}.txt','w').write(h.c+HEAD[m]+h.k+o[:1200])
            if rc==0 and h.true is False: hit('helper '+h.why,m,[h])
            if rc and h.true:
                w=re.sub(r'\d+|`[^`]*`','_',' '.join(o.split()))[:130]; why[w]+=1
                if why[w]<3: open(f'{D}/true{n}.txt','w').write(h.c+'\n'+HEAD[m]+h.k+'\n'+o[:900])
            if rc==0: pool.append(h)
        for _ in range(8 if len(pool)>1 else 0):
            x=caller(m,pool)
            if not x: continue
            s,e,b,d=x; par,cp=(', int *p, int *q, int b',', int32* p, int32* q, int32 b') if m=='cell' else (', int b',', int32 b')
            cl=merge(m,s,e); v=300; c=cnt(m)
            C=f'int f(int *o{par}) {{ {" ".join(b)} return *o; }}'
            def spec(cl,en): return f'int f(int32* o{cp}) {{ owns ctl(o); requires *o == {v}; {" ".join(cl)} ensures {en}; }}'
            hs=pool; tr=(C,spec(cl,f'result == {v+d}')); rc,o=verify(m,hs,tr); ok=rc==0; st['caller true '+('proved' if ok else 'refused')]+=1; st['leak caller '+('proved' if ok else 'refused')]+=any(h.why=='leak' and h.n+'(' in C for h in hs)
            if rc: w='C '+re.sub(r'\d+|`[^`]*`','_',' '.join(o.split()))[:130]; why[w]+=1; why[w]<3 and open(f'{D}/caller{n}_{why[w]}.txt','w').write(C+'\n'+HEAD[m]+'\n'.join(h.k for h in hs)+'\n'+tr[1]+'\n'+o[:900])
            if not ok: continue
            fl=[(cl,f'result == {v+d+R.choice([1,-1])}'),(cl,f'{c} == old({c}) + {d+1 if d>=0 else 1}'),(cl,'0 == 1')]
            if e and m!='cell': k=R.choice(e); fl.append((merge(m,s,e+[k]),'0 == 0'))
            if m!='unit' and e:
                k=R.choice(e); e2=list(e); e2.remove(k); z=[q for q in ('1','2','p','q') if q!=k and (q in 'pq')==(m=='cell')][0]; fl.append((merge(m,s,e2+[z]),'0 == 0'))
            for cc,en in fl:
                rc,o=verify(m,hs,(C,spec(cc,en))); st['caller false '+('ACCEPT' if rc==0 else 'refused')]+=1
                if rc==0: hit('caller',m,hs,(C,spec(cc,en)))
        if time.time()-last>60: last=time.time(); print(n,dict(st),flush=True)
    print(SEED,n,dict(st))
    for a,b in why.most_common(12): print(b,a)
