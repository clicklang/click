import sys; sys.path.insert(0,'.')
from lib import *; from h import *
MKC='struct n *mk(void) { struct n *p = malloc(8); if (p) { p->v = 0; p->w = 0; } return p; }'
MKK=f'resource mn(x: struct n*) {{ if x != 0 {{ {BL("x")} }} }}\nstruct n* mk() {{ produces mn(result); }} by {{ step(); step(); step_until(statement(1).entry); if p == 0 {{ step_until(function.exit); fold(mn(result)); close(); }} else {{ step_until(function.exit); fold(mn(result)); close(); }} }}'
for v,(c,k) in {
 'mk1':(MKC,MKK),
 'mk2':(MKC,MKK.replace('fold(mn(result)); close();','fold(mn(result));')),
 'mk3':(MKC,MKK.replace('step(); step(); step_until(statement(1).entry);','step_until(statement(1).entry);')),
 'mk4':(MKC,MKK.split(' by {')[0]),
}.items(): add(v,1,CS+c,k)
f=Fs['flat']
for cs in 'fcb':
  h=callee(f,'set',cs)
  for v,pf in {'ret':'step_until(call(mk, 0).entry); step(); step(); if t == 0 { unfold(mn(t)); step_until(function.exit); close(); } else { unfold(mn(t)); step_until(call(set, 0).entry); let { g: ha } = step(set, { h: ha }); close(); }',
               'ret2':'step_until(call(mk, 0).entry); step(); step(); if t == 0 { unfold(mn(t)); step_until(function.exit); close(); } else { unfold(mn(t)); step_until(call(set, 0).entry); let { g: ha } = step(set, { h: ha }); step(); close(); }'}.items():
    add(f'lp_{cs}_{v}',1,CS+MKC+'\n'+h[0]+'\nint f(struct o *a, int k) { struct n *t = 0; int i = 0; while (i < k) { t = mk(); if (t == 0) { return 1; } set(a, t); i = i + 1; } return 0; }',
     f.res+'\n'+MKK.split(' by {')[0]+'\n'+h[1]+f'\nint32 f(struct o* a, int32 k) {{ owns ha: held(a); ensures 0 == 0; }} by {{ step_until(loop(0).entry); loop {{ decreases k - i; owns ha: held(a); maintain by {{ {pf} }} }} step_until(function.exit); close(); }}')
if __name__=="__main__": main()
