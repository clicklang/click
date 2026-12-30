import sys; sys.argv=['x','q']
import os; os.makedirs('q',exist_ok=True)
src=open('a.py').read().split('# A freed')[0]; exec(src)
O='consumes p[0..1]; consumes allocation(p, 4); '
E1='extern void lose(int32* x) { consumes x[0..1]; produces uninitialized(x[0..1]); }\nextern void kill(int32* x) { consumes uninitialized(x[0..1]); produces uninitialized(x[0..1]); }\nextern void killp(int32** x) { consumes uninitialized(x[0..1]); produces uninitialized(x[0..1]); }\nextern void set(int32* x) { consumes uninitialized(x[0..1]); produces x[0..1]; }\nextern void end(int32* p) { '+O+'}\n'
L='void lose(int *x); void kill(int *x); void killp(int **x); void set(int *x); void end(int *p);\n'
cp=lambda c,d,s,T='signed',n=0,h=1: f'step_until(call({c}, {n}).entry); apply(bytes::decode_{T}({s})); '+(f'have defined(({s})[0]) by {{ close(); }} ' if h else '')+f'step(); apply(bytes::decode_{T}({d})); have defined(({d})[0]) by {{ close(); }} '
def K(sig,cl,prf): return MK+E1+f'{sig} {{ {cl} }} by {{ {prf} }}'
for c in ('memcpy','mm'):
    # stale after a loss
    for l in ('lose','kill','set'):
        for v,t,ens in (('r',l=='set','0 == 0'),('v',0,'result == 3')):
            for re_ in ('','apply(bytes::decode_signed(&y)); have defined((&y)[0]) by { close(); } '):
                add(f'J_{c}_{l}_{v}_{len(re_)>0}',t and not re_ or (l=='set' and v=='r'),H+MM+L+f'int f(void) {{ int x = 3; int y; {c}(&y, &x, 4); {l}(&y); return y; }}',K('int32 f()',f'ensures {ens};',cp(c,'&y','&x')+f'step(); {re_}{FIN}'))
    add(f'J_{c}_none',1,H+MM+L+f'int f(void) {{ int x = 3; int y; {c}(&y, &x, 4); return y; }}',K('int32 f()','ensures result == 3;',cp(c,'&y','&x')+FIN))
    add(f'J_{c}_xafter',1,H+MM+L+f'int f(void) {{ int x = 3; int y; {c}(&y, &x, 4); x = 4; return y; }}',K('int32 f()','ensures result == 3;',cp(c,'&y','&x')+FIN))
    add(f'J_{c}_xafter4',0,H+MM+L+f'int f(void) {{ int x = 3; int y; {c}(&y, &x, 4); x = 4; return y; }}',K('int32 f()','ensures result == 4;',cp(c,'&y','&x')+f'step(); apply(bytes::decode_signed(&x)); {FIN}'))
    add(f'J_{c}_srclost',0,H+MM+L+f'int f(void) {{ int x = 3; int y; lose(&x); {c}(&y, &x, 4); return y; }}',K('int32 f()','ensures 0 == 0;','step(); step(); step(); apply(bytes::decode_signed(&x)); have defined((&x)[0]) by { close(); } '+cp(c,'&y','&x')+FIN))
    add(f'J_{c}_srclost2',0,H+MM+L+f'int f(void) {{ int x = 3; int y; lose(&x); {c}(&y, &x, 4); return y; }}',K('int32 f()','ensures 0 == 0;',f'step_until(call({c}, 0).entry); step(); apply(bytes::decode_signed(at(call({c}, 0).entry, &x))); apply(bytes::decode_signed(&y)); have defined((&y)[0]) by {{ close(); }} '+FIN))
    # stored pointer cells, freed through hidden/callee/realloc
    cell='struct s { int *p; int k; };\n'
    P2=cp(c,'&a->p','&p','pointer')
    for nm,mid,use,t in (('ok','','int r = a->p == 0; free(p); return r;',1),('free','free(p); ','return a->p == 0;',0),('end','end(p); ','return a->p == 0;',0),('freecell','free(a->p); ','return p == 0;',0),('freecell2','int *z = a->p; free(z); ','return p == 0;',0),('copyout','int *z = a->p; free(p); ','return z == 0;',0),('re','int *z = realloc(p, 8); if (z == 0) { free(p); return 0; } free(z); ','return a->p == 0;',0)):
        for eq in ('','have a->p == p by { close(); } '):
            body=f'int f(struct s *a, int *p) {{ {c}(&a->p, &p, 8); {mid}{use} }}'
            br='step(); step(); branch { true => { step_until(function.exit); close(); } false => {} } ' if nm=='re' else ''
            add(f'K_{c}_{nm}_{len(eq)>0}',t,H+MM+L+cell+body,K('int32 f(struct s* a, int32* p)',f'{O}consumes uninitialized(a->p); produces uninitialized(a->p); ensures 0 == 0;',P2+eq+br+FIN))
    # returned cell holding a freed pointer
    for nm,mid,t in (('ok','',1),('free','free(p); ',0)):
        for k in ('owns','unin'):
            pr='consumes uninitialized(a->p); produces a->p;'
            o='owns p[0..1]; owns allocation(p, 4); ' if t else O
            add(f'M_{c}_{nm}_{k}',t,H+MM+L+cell+f'void f(struct s *a, int *p) {{ {c}(&a->p, &p, 8); {mid} }}',K('void f(struct s* a, int32* p)',o+pr+(' ensures a->p == p;' if k=='owns' else ''),P2+FIN))
    # loops
    for nm,b,t in (('ok',f'{c}(&y, &x, 4); ',1),('lose',f'{c}(&y, &x, 4); kill(&y); ',0),('loseb',f'kill(&y); ',0),('losx',f'{c}(&y, &x, 4); kill(&x); ',0)):
        inner=cp(c,'&y','&x').replace('step_until(call',' step_until(call') if c in b else ''
        add(f'N_{c}_{nm}',t,H+MM+L+f'int f(void) {{ int x = 3; int y = 1; int i = 0; while (i < 2) {{ {b}i = i + 1; }} return y; }}',K('int32 f()','ensures 0 == 0;',f'step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; invariant defined((&y)[0]); decreases 2 - i; maintain by {{ {inner}step_until(loop.back_edge); close(); }} }} {FIN}' if 0 else f'step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; decreases 2 - i; maintain by {{ {inner}close(); }} }} {FIN}'))
    # ranges at return
    for nm,n_,mid,t in (('full','n','',1),('short','n - 1u64','',0),('lost','n','kill8(d); ',0)):
        cc=n_.replace('u64','')
        add(f'Q_{c}_{nm}',t,H+MM+L+f'void kill8(unsigned char *x);\nvoid f(unsigned char *d, const unsigned char *s, unsigned long n) {{ {c}(d, s, {cc}); {mid} }}',K('extern void kill8(uint8* x) { consumes uninitialized(x[0..1]); produces uninitialized(x[0..1]); }\nvoid f(uint8* d, const uint8* s, uint64 n)','requires d != 0 and s != 0; requires 2u64 <= n; requires n < 100u64; consumes uninitialized(d[0..n]); produces d[0..n]; views s[0..n];',f'step(); apply(bytes::copied_bytes(d, old(s), {n_})); {FIN}'))
    # part of struct through written_part at a wrong offset
    st='struct r { int a; int b; };\n'
    for nm,ln,t in (('8',8,1),('4',4,0),('7',7,0)):
        add(f'R_{c}_{nm}',t,H+MM+L+st+f'int f(struct r *d, const struct r *s) {{ {c}(d, s, {ln}); return d->b; }}',K('int32 f(struct r* d, const struct r* s)','consumes uninitialized(*d); views *s; ensures 0 == 0;',f'have defined(s->b) by {{ close(); }} apply(bytes::decode_signed(&s->b)); step(); apply(bytes::representation_part((d as Pointer) as (uint8*), old((s as Pointer) as (uint8*)), {ln}u64, 4u64, {min(4,ln-4) or 4}u64)); apply(bytes::decode_signed(&d->b)); have defined(d->b) by {{ close(); }} {FIN}'))
# rejoin
for l,t in (('kill',0),('set',1)):
    for i in (0,1,2):
        for f in ('ret','read','loop'):
            b={'ret':f'{l}(a + {i});','read':f'{l}(a + {i}); r = a[{i}];','loop':f'while (i < 2) {{ {l}(a + {i}); i = i + 1; }} r = a[{i}];'}[f]
            lp='step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } ' if f=='loop' else ''
            for h in ('','have defined(a[%d]) by { close(); } '%i):
                add(f'S_{l}_{i}_{f}_{len(h)>0}',t,H+L+f'int f(int *a) {{ int i = 0; int r = 0; {b} return r; }}',K('int32 f(int32* a)','owns a[0..3]; ensures 0 == 0;',h+lp+FIN))
