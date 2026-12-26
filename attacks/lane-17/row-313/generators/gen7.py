import os,shutil
d='g7'; shutil.rmtree(d,ignore_errors=True); os.mkdir(d)
V='struct vec { int *data; int len; int cap; };\nstruct box { int tag; struct vec *v; };\n'
# child extent read from p->data (fixed four cells) or p->len; box with or without fields
CH={'plain':('resource C(p: struct vec*) { owns *p; owns p->data[0..4]; }\n',0),'inst':('resource C(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }\n',1)}
s=lambda k:'step();\n'*k
for cn,(cd,ci) in CH.items():
  bd=cd+('resource B(p: struct box*) { owns *p; owns C(p->v); }\n' if not ci else 'resource B(p: struct box*) { field size: int32; owns *p; owns inner: C(p->v); fact inner.cap == size; }\n')
  r='l' if ci else 'B(n)'; own=('l: ' if ci else '')+'B(n)'
  def op(b,ci=ci,r=r): return (f'let {{ inner: w1 }} = unfold({r});\nunfold(w1);\n{b}fold(w1);\nfold({r});\n' if ci else f'unfold({r});\nunfold(C(n->v));\n{b}fold(C(n->v));\nfold({r});\n')
  def child2(a,b,ci=ci,r=r): # child opened twice within one opening
    return (f'let {{ inner: w1 }} = unfold({r});\nunfold(w1);\n{a}fold(w1);\nunfold(w1);\n{b}fold(w1);\nfold({r});\n' if ci else f'unfold({r});\nunfold(C(n->v));\n{a}fold(C(n->v));\nunfold(C(n->v));\n{b}fold(C(n->v));\nfold({r});\n')
  SW='n->v->data = w; '; T='n->v->len = 1; '; Q='*q = 1; '
  P={ # c body, proof, swaps?
   'swap':(SW,op(s(1)),1),'touch':(T,op(s(1)),0),
   'touch_swap':(T+SW,op(s(1))+op(s(1)),1),'swap_touch':(SW+T,op(s(1))+op(s(1)),1),
   'empty_swap':(SW,op('')+op(s(1)),1),'swap_empty':(SW,op(s(1))+op(''),1),'empty2_swap_empty':(SW,op('')+op('')+op(s(1))+op(''),1),
   'empty2_touch':(T,op('')+op('')+op(s(1))+op(''),0),
   'child2_swap1':(SW+T,child2(s(1),s(1)),1),'child2_swap2':(T+SW,child2(s(1),s(1)),1),'child2_swap_empty':(SW,child2(s(1),''),1),'child2_empty_swap':(SW,child2('',s(1)),1),
   'child2_touch':(T+Q,child2(s(1),s(1)),0),
   'child2_after':(T+Q+SW,child2(s(1),s(1))+op(s(1)),1),
   # the box is pointed at another child: same shape, other bytes
  }
  for bn,(b,p,sw) in P.items():
    for shape in ('line','tail','loop'):
      for claim in ('sep','ok','at'):
        z=f'separate({r}, memory(*z))'
        ct=f'owns {own};\nowns *q;\n'+('requires n->v->data == d;\n' if 0 else '')
        ct=f'owns {own};\nowns *q;\nowns w[0..4];\n'
        if sw: # w is given up for the old buffer
          if shape=='loop': continue
          ct=f'owns {own};\nowns *q;\nconsumes w[0..4];\n'
        if claim=='sep': ct+=f'requires {z};\nensures {z};\n'
        if claim=='at': ct+=f'ensures contains({r}, at(function.entry, {r}));\n'
        body=b; pr=p+'step_until(function.exit);\nclose();\n'
        if shape=='tail': body=b+T; pr=p+op(s(1))+'step_until(function.exit);\nclose();\n'
        if shape=='loop':
          I=f'invariant {z};\n' if claim=='sep' else ''
          if claim=='at': continue
          body=f'int i = 0; while (i < 3) {{ {b}i = i + 1; }}'
          pr=f'step_until(loop(0).entry);\nloop {{\ninvariant 0 <= i;\ninvariant i <= 3;\n{I}decreases 3 - i;\nowns {own};\nowns *q;\nowns w[0..4];\nmaintain by {{\n{p}step();\nclose();\n}}\n}}\nstep_until(function.exit);\nclose();\n'
        tag='FALSE' if sw and claim!='ok' else 'true'
        f=f'{cn}__{bn}__{shape}__{claim}_{tag}'
        open(f'{d}/{f}.c','w').write(V+f'void f(struct box *n, int *q, int *z, int *w) {{\n    {body}\n}}\n')
        open(f'{d}/{f}.click','w').write(f'import click::separation;\nverifying "{f}.c";\n{bd}void f(struct box* n, int32* q, int32* z, int32* w) {{\n{ct}}} by {{\n{pr}}}\n')
