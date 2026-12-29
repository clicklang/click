import sys; from lib import *; from mk import MKC,MKK; import h; h.P.clear(); from h import *
AL='t = malloc(8); if (t == 0) { return 1; } t->v = 0; t->w = 0; '
AP='step_until(assignment(t, 1).entry); step(); '
def A(f,cs,n,use,objs,before,body,after,pb,pm,pa,inv='',loc='',src='m',decl='',cdecl='',tail=''):
    N={0:'',1:'{0}->p != 0;',2:'',3:'{0}->k != 0;'}[f.opt]
    if f.opt==1 and cs=='f': N='h{0}.q != 0;'
    req=' '.join(f.req.replace('o !=',o+' !=')+f' owns h{o}: held({o});'+(' requires '+N if N else '').format(o) for o in objs)
    li=' '.join(f'owns h{o}: held({o}); '+('invariant '+N.format(o) if N else '') for o in objs)
    hs=[callee(f,x,cs) for x in use]
    c=CS+cdecl+'\n'.join(x[0] for x in hs)+f'\nint f({", ".join("struct o *"+o for o in objs)}, int k) {{ int u = 0; struct n *s = 0; struct n *t = 0; int i = 0; {before} while (i < k) {{ {AL}{body} i = i + 1; }} {after} return u; }}'
    k=f.res+'\n'+decl+'\n'.join(x[1] for x in hs)+f'\nint32 f({", ".join("struct o* "+o for o in objs)}, int32 k) {{ {req} ensures 0 == 0; }} by {{ {pb} step_until(loop(0).entry); loop {{ decreases k - i; {li} {inv} maintain by {{ step(); if t == 0 {{ step_until(function.exit); close(); }} else {{ step(); step(); step(); {pm} close(); }} }} }} {pa} step_until(function.exit); close(); }}'
    add(f'{f.name}_{cs}_{n}',1,c,k)
S_=lambda n,o='a',i=0:f'step_until(call({n}, {i}).entry); let {{ g: h{o} }} = step({n}, {{ h: h{o} }}); '
LK='step_until(call(look, 0).entry); step(look, { h: ha }); '
SW='step_until(call(swap, 0).entry); let { g: ha, d: hb } = step(swap, { h: ha, e: hb }); '
for f in Fs.values():
  if f.opt==2: continue
  for cs in 'fcb':
    a=lambda n,*x,**k:A(f,cs,n,*x,**k)
    rf='let {0} = 0;'
    ri=f.opn('ha','a',lambda s:f.ref('ha','a','p' ))
    kn=lambda o='a':f.opk('h'+o,o,lambda s:f.ref('h'+o,o,'p')+' ')
    a('look',['set','look'],'a','','u = look(a); set(a, t);','','',LK+S_('set'),'')
    a('two',['set','xch'],'a','','t = xch(a, t); set(a, t);' if 0 else 'set(a, t); u = u + 1;' if 0 else 'set(a, t);','u = 1;','',S_('set'),'')
    a('other',['set'],'ab','','set(b, t);','','',S_('set','b'),'')
    a('swap',['set','swap'],'ab','','set(b, t); swap(a, b);','','',S_('set','b')+SW,'')
    a('null',['set'],'a','','set(a, t); t = 0;','','',S_('set')+'step(); ','')
    a('refold',['set'],'a','','set(a, t);','','',S_('set')+kn(),'')                  # way round: unfold and fold after the call
    a('refoldb',['set'],'a','','set(a, t);','','',kn()+S_('set'),'')               # ... before the call
    a('inv',['set'],'a','','set(a, t);','','',S_('set'),'',inv='invariant ha.q == a->p;')
    a('xchnull',['xch'],'a','','t = xch(a, t); free(t); t = 0;','','',S_('xch')+'step(); step(); step(); ','')
    a('xchs',['xch'],'a','','s = xch(a, t); free(s); s = 0; t = 0;','','',S_('xch')+'step(); step(); step(); step(); ','')
main()
