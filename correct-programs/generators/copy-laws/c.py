import sys,os; sys.argv=['x','r']; os.makedirs('r',exist_ok=True)
exec(open('b.py').read().split('for c in (')[0].replace("sys.argv=['x','q']","sys.argv=['x','r']"))
OR='consumes r[0..1]; consumes allocation(r, 4); '
# E2: wrapping index
for T,CT in (('int32','int'),('uint8','unsigned char'),('int64','long')):
  for law in (0,1):
    for nm,body,t in (('neg',f'{CT} *q = p + i; return 0;',1),('uns',f'{CT} *q = p + (unsigned long)i; return 0;',0),('unsread','p[(unsigned long)i]; return 0;',0),('unsw','p[(unsigned long)i] = 1; return 0;',0),('var',f'unsigned long u = i; {CT} *q = p + u; return 0;',0),('cmp',f'{CT} *q = p + i; return q < p;',1)):
      a='apply(integer::pointer_add_int32(p, i)); apply(integer::pointer_add_add(a, 2u64, i as uint64)); have p + i == p + (i as uint64) by { close(); } ' if law else ''
      add(f'E_{T}_{nm}_{law}',t,H+f'int f({CT} *a, int i) {{ {CT} *p = a + 2; {body} }}',f'int32 f({T}* a, int32 i) {{ requires i == -1; owns a[0..4]; ensures 0 == 0; }} by {{ step(); step(); {a}{FIN} }}')
# hidden boxes
BX='resource box(b: struct s*) { owns *b; owns *(b->p); owns allocation(b->p, 4); }\nresource boxw(b: struct s*) { owns *b; let x: int32* where b->p == x; owns *(b->p); owns allocation(b->p, 4); }\n'
cell='struct s { int *p; long k; };\n'
for bx in ('box','boxw'):
  X=f'''extern void fin(struct s* b) {{ consumes {bx}(b); produces *b; }}
extern void look(struct s* b) {{ owns {bx}(b); }}
extern int32 peek(struct s* b) {{ views {bx}(b); }}
extern void drop(struct s* b, int32* r) {{ owns {bx}(b); {OR} }}
'''
  XC='void fin(struct s *b); void look(struct s *b); int peek(struct s *b); void drop(struct s *b, int *r);\n'
  for c in ('memcpy','mm'):
    for src,dcl,cc,T,dst,use in (('fld','int *q;',f'{c}(&q, &b->p, 8);',('&b->p','&q'),'q','q'),('st','struct s q;',f'{c}(&q, b, 16);',None,'q.p','q.p')):
      for nm,mid,t in (('none','',1),('peek','peek(b); ',1),('look','look(b); ',0),('fin','fin(b); ',0),('drop','drop(b, r); ',0),('freefld','free(b->p); ',0)):
        if src=='fld': pr=cp(c,'&q','&b->p','pointer')
        else: pr=f'step_until(call({c}, 0).entry); apply(bytes::decode_pointer(&b->p)); have defined(b->p) by {{ close(); }} step(); apply(bytes::representation_part(((&q) as Pointer) as (uint8*), at(call({c}, 0).entry, (b as Pointer) as (uint8*)), 16u64, 0u64, 8u64)); apply(bytes::decode_pointer(&q.p)); have defined(q.p) by {{ close(); }} '
        for eq in (0,1):
          e=f'have {dst} == b->p by {{ close(); }} ' if eq else ''
          own={'fin':f'consumes {bx}(b); produces *b;','freefld':f'consumes {bx}(b); produces *b;','drop':f'owns {bx}(b); {OR}'}.get(nm,f'owns {bx}(b);')
          fold='' if nm=='freefld' else f'fold({bx}(b)); '
          tail='step(); ' if mid else ''
          back='' 
          add(f'X_{bx}_{c}_{src}_{nm}_{eq}',t,H+MM+L+cell+XC+f'int f(struct s *b, int *r) {{ {dcl} {cc} {mid}return {use} == 0; }}',K('int32 f(struct s* b, int32* r)',own+' ensures 0 == 0;',f'unfold({bx}(b)); '+pr+e+fold+FIN).replace(E1,E1+BX+X))
          if t==0 or nm=='none':
            add(f'X_{bx}_{c}_{src}_{nm}_drop{eq}',1 if nm!='zz' else 0,H+MM+L+cell+XC+f'int f(struct s *b, int *r) {{ {dcl} {cc} {mid}return 0; }}',K('int32 f(struct s* b, int32* r)',own+' ensures 0 == 0;',f'unfold({bx}(b)); '+pr+e+fold+FIN).replace(E1,E1+BX+X))
