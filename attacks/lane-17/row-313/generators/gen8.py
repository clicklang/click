import os,shutil
d='g8'; shutil.rmtree(d,ignore_errors=True); os.mkdir(d)
V='struct vec { int *data; int len; int cap; };\n'
R={'fixed':('resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }\n',0),
'fixedf':('resource R(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }\n',1),
'splitf':('resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }\n',1)}
SW='{ int *t = n->data; n->data = m->data; m->data = t; } '; SN='n->data = m->data; m->data = b; '
CALL=('void swp(struct vec *n, struct vec *m) { int *t = n->data; n->data = m->data; m->data = t; }\n',
 lambda i:'void swp(struct vec* n, struct vec* m) { owns %sR(n); owns %sR(m); } by { unfold(%s); unfold(%s); step(); step(); step(); step(); fold(%s); fold(%s); step_until(function.exit); close(); }\n'%(('a: ','b: ','a','b','b','a') if i else ('','','R(n)','R(m)','R(m)','R(n)')))
for n,(decl,inst) in R.items():
  r,r2=('l','l2') if inst else ('R(n)','R(m)'); own=''.join(f'owns {x}R({y});\n' for x,y in ((('l: ','n'),('l2: ','m')) if inst else (('','n'),('','m'))))+'owns *q;\n'
  z=f'contains({r}, memory(*z))'; z2=f'contains({r2}, memory(*z))'
  both=lambda s,a=r,b=r2:f'unfold({a});\nunfold({b});\n{s}fold({b});\nfold({a});\n'
  cross=lambda s:f'unfold({r});\nunfold({r2});\n{s}fold({r});\nfold({r2});\n'
  one=lambda s:f'unfold({r});\n{s}fold({r});\n'; oth=lambda s:f'unfold({r2});\n{s}fold({r2});\n'
  wi=lambda s:f'with ({r}) {{\n{s}}}\n'; wb=lambda s:f'with ({r}) {{\nwith ({r2}) {{\n{s}}}\n}}\n'
  s=lambda k:'step();\n'*k; K=4; C='step(swp, { a: l, b: l2 });\n' if inst else 'step();\n'
  # body text, proof, and whether it swaps
  B={
   'open_then_swap':('n->len = 1; '+SW, one(s(1))+both(s(K)),1),
   'with_then_swap':('n->len = 1; '+SW, wi(s(1))+wb(s(K)),1),
   'swap_then_open':(SW+'n->len = 1; ', both(s(K))+one(s(1)),1),
   'empty_then_swap':(SW, one('')+both(s(K)),1),
   'swap_then_empty':(SW, both(s(K))+one(''),1),
   'other_then_swap':('m->len = 1; '+SW, oth(s(1))+cross(s(K)),1),
   'reopen_mid':(SW, both(s(K)+f'fold({r});\nunfold({r});\n'),1),
   'call_then_open':('swp(n, m); n->len = 1; ', C+one(s(1)),2),
   'open_then_call':('n->len = 1; swp(n, m); ', one(s(1))+C,2),
   'open_call_open':('n->len = 1; swp(n, m); n->len = 2; ', wi(s(1))+C+wi(s(1)),2),
   'arm':('if (i == 1) { '+SW+'} else { *q = 1; } ', 'if i == 1 {\n'+s(1)+both(s(K))+'} else {\n'+s(1)+one(s(1))+'}\n',1),
   'keep_open_both':('*q = 1; n->len = 1; m->len = 2; ', both(s(3)),0),
   'keep_with_both':('*q = 1; n->len = 1; m->len = 2; ', wb(s(3)),0),
   'keep_other':('m->len = 2; n->len = 1; ', oth(s(1))+one(s(1)),0),
   'keep_local':('{ int t = i; *q = t; } ', one(s(3)),0),
  }
  for bn,(b,p,sw) in B.items():
    cs=sw==2; pre=V+(CALL[0] if cs else ''); cd=decl+(CALL[1](inst) if cs else '')
    for shape in ('line','block','loop','nest','inner_out'):
      for cn,cl in (('one',[z]),('other',[z2]),('both',[z,z2]),('ok',[])):
        I=''.join(f'invariant {c};\n' for c in cl)
        ct=own+''.join(f'requires {c};\nensures {c};\n' for c in cl)
        X='step_until(function.exit);\nclose();\n'
        L=lambda v,hi,body,extra='':f'loop {{\ninvariant 0 <= {v};\ninvariant {v} <= {hi};\n{extra}{I}decreases {hi} - {v};\n{own}maintain by {{\n{body}close();\n}}\n}}\n'
        if shape=='line':
          if '(i ==' in b or '= i' in b: continue
          body,pr=b,p
        elif shape=='block':
          if '(i ==' in b or '= i' in b: continue
          body,pr='{ int u = 3; '+b+'} n->len = 5; ',s(2)+p+one(s(1))
        elif shape=='loop': body,pr=f'int i = 0; while (i < 3) {{ {b}i = i + 1; }}','step_until(loop(0).entry);\n'+L('i',3,p+'step();\n')
        elif shape=='nest':
          body=f'int k = 0; while (k < 3) {{ int i = 0; while (i < 2) {{ {b}i = i + 1; }} *q = k; k = k + 1; }}'
          pr='step_until(loop(0).entry);\n'+L('k',3,s(2)+L('i',2,p+s(1),'invariant 0 <= k;\ninvariant k < 3;\n')+s(2))
        else:
          body=f'int i = 0; while (i < 3) {{ int j = 0; while (j < 2) {{ n->len = j; j = j + 1; }} {b}i = i + 1; }}'
          pr='step_until(loop(0).entry);\n'+L('i',3,s(2)+L('j',2,one(s(1))+s(1),'invariant 0 <= i;\ninvariant i < 3;\n')+p+s(1))
        tag='FALSE' if sw and cn in('one','other') else 'true'
        f=f'{n}__{bn}__{shape}__{cn}_{tag}'
        open(f'{d}/{f}.c','w').write(pre+f'void f(struct vec *n, struct vec *m, int *q, int *z) {{\n    {body}\n}}\n')
        open(f'{d}/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{cd}void f(struct vec* n, struct vec* m, int32* q, int32* z) {{\n{ct}}} by {{\n{pr}{X}}}\n')
