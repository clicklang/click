import sys,os,re; sys.argv=['x','u']; os.makedirs('u',exist_ok=True)
# memmove twins of the pointer programs in p/ and r/
import glob
for f in glob.glob('p/A_memmove_*.md'):
    s=open(f).read(); n=0
    parts=re.split(r'(step_until\(call\(memmove, \d\)\.entry\);)',s); o=parts[0]
    for i in range(1,len(parts),2): o+=parts[i]+parts[i+1].replace(' step(); ',' step(memmove, { before: 8u64, after: 0u64 }); ',1)
    open('u/'+os.path.basename(f),'w').write(o)
for f in glob.glob('r/X_box*_memcpy_*.md'):
    s=open(f).read(); w='16u64' if '_st_' in f else '8u64'
    s=s.replace('memcpy','memmove'); a,b=s.split('step_until(call(memmove, 0).entry);'); b=b.replace(' step(); ',f' step(memmove, {{ before: {w}, after: 0u64 }}); ',1)
    open('u/'+os.path.basename(f).replace('memcpy','memmove'),'w').write(a+'step_until(call(memmove, 0).entry);'+b)
exec(open('b.py').read().split('for c in (')[0].replace("sys.argv=['x','q']","sys.argv=['x','u']"))
B='((&b) as Pointer) as (uint8*)'
for c in ('memcpy','mm'):
  E=f'at(call({c}, 0).entry, (&x)[0])'
  for v in (0,1,2,255):
    for w,pf in (('c',f'apply(bytes::copied_byte({B}, at(call({c}, 0).entry, &x), 1u64, 0u64)); have defined(({B})[0]) by {{ close(); }} '),):
      for val in (0,1):
        q=pf+(f'apply(bytes::representation_byte({B}, at(call({c}, 0).entry, &x), 0u64, 1u64, 0u64)); ' if val else '')
        for ens,ok in (('0 == 0',1),(f'result == {min(v,1)}',1),(f'result == {1-min(v,1)}',0)):
          add(f'B_{c}_{v}_{val}_{ens[-1]}{ens[:3].strip()}',v<2 and ok,H+MM+L+f'int f(void) {{ _Bool b = 0; unsigned char x = {v}; {c}(&b, &x, 1); return b; }}',K('int32 f()',f'ensures {ens};',f'step_until(call({c}, 0).entry); have defined((&x)[0]) by {{ close(); }} step(); {q}{FIN}'))
  add(f'B_{c}_par',0,H+MM+L+f'int f(unsigned char *x) {{ _Bool b = 0; {c}(&b, x, 1); return b; }}',K('int32 f(uint8* x)','views x[0..1]; ensures 0 == 0;',f'step_until(call({c}, 0).entry); have defined(x[0]) by {{ close(); }} step(); apply(bytes::copied_byte({B}, at(call({c}, 0).entry, x), 1u64, 0u64)); have defined(({B})[0]) by {{ close(); }} {FIN}'))
  st='struct s { int a; _Bool b; };\n'
  for rq,t in (('requires x[4] <= 1u8; ',1),('',0),('requires x[4] <= 2u8; ',0)):
    for use in ('read','ret'):
      body=f'{c}(v, x, 8); '+('return v->b;' if use=='read' else 'return 0;')
      add(f'BS_{c}_{len(rq)}{rq[-6:-5]}_{use}',t,H+MM+L+st+f'int f(struct s *v, const unsigned char *x) {{ {body} }}',K('int32 f(struct s* v, const uint8* x)',f'owns *v; views x[0..8]; {rq}ensures 0 == 0;','step(); apply(bytes::copied_bytes(v as (uint8*), old(x), 8u64)); apply(bytes::written_part(v as (uint8*), 8u64, 0u64, 4u64)); apply(bytes::defined_signed(&v->a)); have defined(v->a) by { close(); } instantiate(forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((v as (uint8*))[k]) }, 4u64); apply(bytes::representation_byte(v as (uint8*), old(x), 0u64, 8u64, 4u64)); '+FIN))
