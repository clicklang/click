import sys,os; sys.argv=['x','s']; os.makedirs('s',exist_ok=True)
exec(open('b.py').read().split('for c in (')[0].replace("sys.argv=['x','q']","sys.argv=['x','s']"))
c='memcpy'
# element types, one local
for CT,KT,law,v in (('int','int32','signed','3'),('unsigned','uint32','unsigned','3'),('long','int64','signed','3'),('short','int16','signed','3'),('char','int8','signed','3'),('float','float32','float','1.5f'),('double','float64','float','1.5'),('_Bool','bool','unsigned','1'),('int *','int32*','pointer','0'),('enum e','int32','signed','E1')):
    pre='enum e { E0, E1 };\n' if 'enum' in CT else ''
    sz='sizeof(x)'
    use='return y == y;' if CT!='int *' else 'return y == 0;'
    p0=f'step_until(call(memcpy, 0).entry); '
    raw='have defined(((&x) as Pointer as (uint8*))[0]) by { close(); } '
    prf=cp(c,'&y','&x',law) if law!='float' else p0+'have defined((&x)[0]) by { close(); } step(); have defined((&y)[0]) by { close(); } '
    add(f'ty_{KT.replace("*","p")}_{CT[:2].strip()}',1,H+pre+f'int f(void) {{ {CT} x = {v}; {CT} y; memcpy(&y, &x, {sz}); {use} }}',K('int32 f()','ensures 0 == 0;',prf+FIN))
    add(f'ty_{KT.replace("*","p")}_{CT[:2].strip()}_plain',1,H+pre+f'int f(void) {{ {CT} x = {v}; {CT} y; memcpy(&y, &x, {sz}); {use} }}',K('int32 f()','ensures 0 == 0;',FIN))
FA=lambda T,w,law: f'step(); have forall (i: uint64) {{ i < n implies defined(d[i]) }} by {{ intro() {{ intro() {{ have defined(old(s[i])) by {{ close(); }} apply(bytes::representation_part((d as Pointer) as (uint8*), old((s as Pointer) as (uint8*)), n * {w}u64, i * {w}u64, {w}u64)); apply(bytes::decode_{law}(old(s + i))); apply(bytes::decode_{law}(d + i)); close(); }} }} }} '
for CT,KT,w,law in (('int','int32',4,'signed'),('long','int64',8,'signed'),('unsigned char','uint8',1,'unsigned'),('double','float64',8,'signed')):
    add(f'arr_{KT}',1,H+f'void f({CT} *d, const {CT} *s, unsigned long n) {{ memcpy(d, s, n * sizeof(*d)); }}',f'void f({KT}* d, const {KT}* s, uint64 n) {{ requires d != 0 and s != 0; requires n < 1000u64; consumes uninitialized(d[0..n]); produces d[0..n]; views s[0..n]; }} by {{ {FA(KT,w,law)}{FIN} }}')
    add(f'arrown_{KT}',1,H+f'void f({CT} *d, const {CT} *s, unsigned long n) {{ memcpy(d, s, n * sizeof(*d)); }}',f'void f({KT}* d, const {KT}* s, uint64 n) {{ requires d != 0 and s != 0; requires n < 1000u64; owns d[0..n]; views s[0..n]; }} by {{ {FA(KT,w,law)}{FIN} }}')
    c4=''.join(f'have defined(s[{i}]) by {{ close(); }} apply(bytes::decode_{law}(s + {i})); ' for i in range(4))+'step(); '+''.join(f'apply(bytes::representation_part((d as Pointer) as (uint8*), old((s as Pointer) as (uint8*)), {4*w}u64, {i*w}u64, {w}u64)); apply(bytes::decode_{law}(d + {i})); have defined(d[{i}]) by {{ close(); }} ' for i in range(4))
    add(f'arr4_{KT}',1,H+f'void f({CT} *d, const {CT} *s) {{ memcpy(d, s, 4 * sizeof(*d)); }}',f'void f({KT}* d, const {KT}* s) {{ consumes uninitialized(d[0..4]); produces d[0..4]; views s[0..4]; }} by {{ {c4}{FIN} }}')
# struct with a double, returned whole
for CT,KT,law in (('double','float64',None),('float','float32',None),('long','int64','signed'),('int *','int32*','pointer')):
    o=8; w=4 if CT=='float' else 8; tot=16; o=4 if CT=='float' else 8; tot=8 if CT=='float' else 16
    pr=f'have defined(s->k) by {{ close(); }} have defined(s->v) by {{ close(); }} apply(bytes::decode_signed(&s->k)); '+(f'apply(bytes::decode_{law}(&s->v)); ' if law else '')+f'step(); apply(bytes::representation_part((d as Pointer) as (uint8*), old((s as Pointer) as (uint8*)), {tot}u64, 0u64, 4u64)); apply(bytes::representation_part((d as Pointer) as (uint8*), old((s as Pointer) as (uint8*)), {tot}u64, {o}u64, {w}u64)); apply(bytes::decode_signed(&d->k)); have defined(d->k) by {{ close(); }} '+(f'apply(bytes::decode_{law}(&d->v)); ' if law else '')+'have defined(d->v) by { close(); } '
    add(f'st_{KT.replace("*","p")}',1,H+f'struct r {{ int k; {CT} v; }};\nvoid f(struct r *d, const struct r *s) {{ memcpy(d, s, sizeof(*d)); }}',f'void f(struct r* d, const struct r* s) {{ owns *d; views *s; }} by {{ {pr}{FIN} }}')
# loop body fills a local by copy
for nm,inv,post in (('a','','close(); '),('b','invariant defined((&y)[0]); ','close(); '),('c','invariant defined((&y)[0]); ','step_until(loop.back_edge); have defined((&y)[0]) by { close(); } close(); '),('d','','step(); step(); have defined((&y)[0]) by { close(); } close(); '),('e','','step(); step(); step(); have defined((&y)[0]) by { close(); } close(); ')):
  for decl in ('int y = 1;','int y;'):
    b=cp('memcpy','&y','&x')
    use='return y;' if decl!='int y;' else 'return 0;'
    if decl=='int y;' and inv: continue
    add(f'loop_{nm}_{"i" if "1" in decl else "u"}',1,H+f'int f(void) {{ int x = 3; {decl} int i = 0; while (i < 2) {{ memcpy(&y, &x, 4); i = i + 1; }} {use} }}',f'int32 f() {{ ensures 0 == 0; }} by {{ step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; {inv}decreases 2 - i; maintain by {{ {b}{post}}} }} {FIN} }}')
add('loop_param',1,H+'int f(int *y, const int *x) { int i = 0; while (i < 2) { memcpy(y, x, 4); i = i + 1; } return y[0]; }','int32 f(int32* y, const int32* x) { owns y[0..1]; views x[0..1]; ensures 0 == 0; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; maintain by { '+cp('memcpy','y','x')+'close(); } } '+FIN+' }')
for d,s_,n,t in ((1,0,2,1),(0,1,2,1)):
    l='step(memmove, { before: '+('1u64, after: 0u64' if d else '0u64, after: 1u64')+' }); '
    add(f'mv{d}{s_}',t,H+f'int f(unsigned char *a) {{ memmove(a + {d}, a + {s_}, {n}); return a[1]; }}','int32 f(uint8* a) { owns a[0..3]; ensures 0 == 0; } by { have defined(a[0]) by { close(); } have defined(a[1]) by { close(); } have defined(a[2]) by { close(); } '+f'{l}apply(bytes::copied_byte(a + {d}, old(a + {s_}), 2u64, 0u64)); apply(bytes::copied_byte(a + {d}, old(a + {s_}), 2u64, 1u64)); have defined(a[{d}]) by {{ close(); }} have defined(a[{d+1}]) by {{ close(); }} {FIN} }}')
