import sys; from lib import *; from h import *
for f in Fs.values():
  if f.opt==2: continue
  for cs in 'fcb':
    N={0:'',1:'a->p != 0;',3:'a->k != 0;'}[f.opt]
    if f.opt==1 and cs=='f': N='ha.q != 0;'
    st,sk=callee(f,'set',cs); xc,xk=callee(f,'xch',cs)
    for n,(b,c,body,p,use) in {
     'dset':('','','set(a, t);','step_until(call(set, 0).entry); let { g: ha } = step(set, { h: ha }); ','s'),
     'dsetuse':('','','set(a, t); u = t == 0;','step_until(call(set, 0).entry); let { g: ha } = step(set, { h: ha }); step(); ','s'),
     'dxch':('','','t = xch(a, t); free(t);','step_until(call(xch, 0).entry); let { g: ha } = step(xch, { h: ha }); step(); step(); ','x'),
     'dfree':('','','free(t);','step(); ','')}.items():
      for w in ('while','once'):
        req=f.req.replace('o !=','a !=')+' owns ha: held(a);'+(' requires '+N if N else '')
        iv=('invariant '+N) if N else ''
        h=({'s':st,'x':xc,'':''}[use]); hk={'s':sk,'x':xk,'':''}[use]
        bd=f't = malloc(8); if (t == 0) {{ return 1; }} t->v = 0; t->w = 0; {body}'
        c=CS+h+f'\nint f(struct o *a, int k) {{ int u = 0; struct n *t = 0; int i = 0; '+(f'while (i < k) {{ {bd} i = i + 1; }}' if w=='while' else bd)+' return u; }'
        go=('step(); ' if w=='while' else 'step_until(statement(3).entry); step(); ')+'if t == 0 { step_until(function.exit); close(); } else { step(); step(); step(); '+p
        pf=f'step_until(loop(0).entry); loop {{ decreases k - i; owns ha: held(a); {iv} maintain by {{ {go} close(); }} }} }} step_until(function.exit); close();' if w=='while' else go+'step_until(function.exit); close(); }'
        add(f'{f.name}_{cs}_{n}_{w}',1,c,f.res+'\n'+hk+f'\nint32 f(struct o* a, int32 k) {{ {req} ensures 0 == 0; }} by {{ {pf} }}')
main()
