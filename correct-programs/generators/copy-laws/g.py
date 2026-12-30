import sys,os; sys.argv=['x','t']; os.makedirs('t',exist_ok=True)
exec(open('b.py').read().split('for c in (')[0].replace("sys.argv=['x','q']","sys.argv=['x','t']"))
Q=lambda n:f'((&{n}) as Pointer) as (uint8*)'
for CT,v,w in (('float','1.5f',4),('double','1.5',8),('_Bool','1',1),('enum e','E1',4),('int','3',4)):
  pre='enum e { E0, E1 };\n' if 'enum' in CT else ''
  n=CT.replace(' ','').strip('_')
  fa=lambda x: f'forall (k: uint64) {{ 0u64 <= k and k < {w}u64 implies defined(({Q(x)})[k]) }}'
  pr=f'step_until(call(memcpy, 0).entry); have {fa("x")} by {{ close(); }} step(); apply(bytes::copied_bytes({Q("y")}, at(call(memcpy, 0).entry, {Q("x")}), {w}u64)); '
  one=f'step_until(call(memcpy, 0).entry); have defined(({Q("x")})[0]) by {{ close(); }} step(); apply(bytes::copied_byte({Q("y")}, at(call(memcpy, 0).entry, {Q("x")}), 1u64, 0u64)); apply(bytes::representation_byte({Q("y")}, at(call(memcpy, 0).entry, {Q("x")}), 0u64, 1u64, 0u64)); have ({Q("y")})[0] <= 1u8 by {{ close(); }} '
  C=H+pre+f'int f(void) {{ {CT} x = {v}; {CT} y; memcpy(&y, &x, {w}); return y == y; }}'
  add(f'{n}_bytes',1,C,K('int32 f()','ensures 0 == 0;',pr+FIN))
  add(f'{n}_bytes2',1,C,K('int32 f()','ensures 0 == 0;',pr+f'have defined((&y)[0]) by {{ close(); }} '+FIN))
  if w==1: add(f'{n}_one',1,C,K('int32 f()','ensures 0 == 0;',one+FIN))
  add(f'{n}_uns',1,C,K('int32 f()','ensures 0 == 0;',cp('memcpy','&y','&x','unsigned')+FIN))
  add(f'{n}_none',1,C,K('int32 f()','ensures 0 == 0;',FIN))
  P=H+pre+f'struct r {{ int k; {CT} v; }};\nint f(struct r *d, const struct r *s) {{ memcpy(d, s, sizeof(*d)); return 0; }}'
  add(f'{n}_struct',1,P,K('int32 f(struct r* d, const struct r* s)','owns *d; views *s; ensures 0 == 0;',FIN))
# loop: a local filled in the body
b=cp('memcpy','&y','&x')
for nm,ct,inv,post in (('split','int y = 1; int i = 0; while (i < 2) { memcpy(&y, &x, 4); i = i + 1; } return 0;','','close(); '),('own','int y = 1; int i = 0; while (i < 2) { memcpy(&y, &x, 4); i = i + 1; } return 0;','owns y; ','close(); '),('after','int y = 1; int i = 0; while (i < 2) { memcpy(&y, &x, 4); i = i + 1; } return y;','invariant forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((((&y) as Pointer) as (uint8*))[k]) }; ','apply(bytes::defined_signed(&y)); close(); '),('store','int y = 1; int i = 0; while (i < 2) { memcpy(&y, &x, 4); y = y; i = i + 1; } return y;','','close(); '),('ptr','int y = 1; int *z = &y; int i = 0; while (i < 2) { memcpy(z, &x, 4); i = i + 1; } return y;','','close(); ')):
  add(f'loop_{nm}',1,H+f'int f(void) {{ int x = 3; {ct} }}',f'int32 f() {{ ensures 0 == 0; }} by {{ step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; {inv}decreases 2 - i; maintain by {{ {b if nm!="ptr" else b.replace("&y","z")}{post}}} }} {FIN} }}')
  add(f'loop_{nm}_plain',1,H+f'int f(void) {{ int x = 3; {ct} }}',f'int32 f() {{ ensures 0 == 0; }} by {{ step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; decreases 2 - i; }} {FIN} }}')
