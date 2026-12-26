import itertools,os
os.makedirs('g10',exist_ok=True)
D='''import click::separation;
verifying "%s.c";
resource C(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..3]; fact p->cap == cap; }
resource R(p: struct vec*) { field size: int32; owns inner: C(p); fact inner.cap == size; }
'''
n=0
for k in (2,3,4):
  for sw in [None]+list(range(k)):
    for names in ('same','alt','diff'):
      for style in ('once','inner2'):      # inner2: child folded and reopened inside each parent opening
        for claim in ('sep','con','mid','entry'):
          body=[];pr=''
          for i in range(k):
            c={'same':'w1','alt':f'w{i%2}','diff':f'v{i}'}[names]
            body.append('m->data = w;' if sw==i else f'm->len = {i};')
            if style=='once': mid=f'unfold({c}); step(); fold({c});'
            else:
              body.append(f'm->len = {i+7};'); mid=f'unfold({c}); step(); fold({c}); unfold({c}); step(); fold({c});'
            pr+=f'let {{ inner: {c} }} = unfold(l); {mid} fold(l); '
            if claim=='mid' and i==0: pr+='have separate(l, memory(*z)) by { close(); } '
          rel='contains' if claim=='con' else 'separate'
          bad = sw is not None and claim!='entry'
          e='at(function.entry, l)' if claim=='entry' else 'l'
          for control in ((False,True) if bad else (False,)):
            name=f'k{k}_s{sw}_{names}_{style}_{claim}'+('__FALSE' if bad and not control else '__control' if control else '')
            r,en=(f'{rel}(l, memory(*z))',f'{rel}({e}, memory(*z))')
            p=pr
            if control: r=en='0 == 0'; p=p.replace('have separate(l, memory(*z)) by { close(); } ','')
            open(f'g10/{name}.c','w').write('struct vec { int *data; int len; int cap; };\nvoid f(struct vec *m, int *z, int *w) { '+' '.join(body)+' }\n')
            open(f'g10/{name}.click','w').write(D%name+f'void f(struct vec* m, int32* z, int32* w) {{ owns l: R(m); consumes w[0..3]; requires {r}; ensures {en}; }} by {{ {p}step_until(function.exit); close(); }}\n'); n+=1
print(n)
