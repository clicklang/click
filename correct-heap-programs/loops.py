import sys; from gen import *; from h import *
MK=('struct n *mk(void) { struct n *p = malloc(8); return p; }',f'resource mn(x: struct n*) {{ if x != 0 {{ {BL("x")} }} }}\nstruct n* mk() {{ produces mn(result); }} by {{ step_until(function.exit); if result == 0 {{ fold(mn(result)); }} else {{ fold(mn(result)); }} }}')
IVS={'f':lambda f,x,o='a':f'invariant {f.ens("h"+o,x)};','c':lambda f,x,o='a':f'invariant {o}->p == {x};'}
IVS['b']=lambda f,x,o='a':IVS['f'](f,x,o)+' '+IVS['c'](f,x,o)
def L(f,cs,name,use,before,body,after,pb,pm,pa,inv='',objs='a',mk=0,qs='q',loose=''):
    N={0:'',1:'{0}->p != 0;',2:'',3:'{0}->k != 0;'}[f.opt]
    if f.opt==1 and cs=='f': N='h{0}.q != 0;'
    req=' '.join(f.req.replace('o !=',o+' !=')+f' owns h{o}: held({o});'+(' requires '+N if N else '').format(o) for o in objs)
    req+=''.join(f' requires {x} != 0; consumes *{x}; consumes allocation({x}, 8);' for x in qs)
    linv=' '.join(f'owns h{o}: held({o}); '+('invariant '+N.format(o) if N else '') for o in objs)
    hs=[callee(f,n,cs) for n in use]+[EX[n] for n in EX if n+'(' in body+after]+([MK] if mk else [])
    c=CS+'\n'.join(h[0] for h in hs)+f'\nint f({", ".join("struct o *"+o for o in objs)}, {"".join(f"struct n *{x}, " for x in qs)}int k) {{ int u = 0; struct n *s = 0; struct n *t = 0; int i = 0; {before} while (i < k) {{ {body} i = i + 1; }} {after} return u; }}'
    k=f.res+'\n'+BLK+'\n'.join(h[1] for h in hs)+f'\nint32 f({", ".join("struct o* "+o for o in objs)}, {"".join(f"struct n* {x}, " for x in qs)}int32 k) {{ {req} ensures 0 == 0; }} by {{ {pb} step_until(loop(0).entry); loop {{ decreases k - i; {linv} {loose} {inv} maintain by {{ {pm} }} }} {pa} step_until(function.exit); close(); }}'
    add(f'{f.name}_{cs}_{name}',1,c,k)
C=lambda n,h='h: ha',i=0:f'step_until(call({n}, {i}).entry); step({n}, {{ {h} }}); '
S_=lambda n,o='a',i=0:f'step_until(call({n}, {i}).entry); let {{ g: h{o} }} = step({n}, {{ h: h{o} }}); '
QL=lambda x:f'owns *{x}; owns allocation({x}, 8); invariant {x} != 0;'
for f in Fs.values():
  for cs in 'fcb':
    if f.opt==2 and cs=='c': continue
    A=lambda n,*a,**k:L(f,cs,n,*a,**k)
    rd=lambda o='a',x='s':(f'{x} = {o}->p;','step_until(assignment(%s, 1).entry); '%x+f.opk('h'+o,o,lambda s:'step(); '+f.ref('h'+o,o,'p')))
    if f.name=='match': rd=lambda o='a',x='s':(f'{x} = get({o});',C('get',f'h: h{o}')); G=['get']
    else: G=[]
    r,rp=rd(); iv=IVS[cs]
    A('look',['look']+G,r,'u = look(a);','u = s == 0;',rp,C('look')+'close();','',inv=iv(f,'s'),qs='')
    A('put',['put']+G,r,'put(a, 5);','u = s == 0;',rp,C('put')+'close();','',inv=iv(f,'s'),qs='')
    A('putin',['put']+G,r,'put(a, i); u = s == 0;','',rp,C('put')+'step_until(assignment(i, 1).entry); close();' if 0 else C('put')+'step(); close();','',inv=iv(f,'s'),qs='')
    QB='owns bq: bk(q);'
    A('xch',['xch'],'','q = xch(a, q);','free(q);',fb('q'),'let {} = unfold(bq); '+S_('xch')+'step(); '+fb('q')+'step(); close();','let {} = unfold(bq); ',loose=QB)
    A('xch2',['xch'],'','q = xch(a, q); q->v = i;','free(q);',fb('q'),'let {} = unfold(bq); '+S_('xch')+'step(); step(); '+fb('q')+'step(); close();','let {} = unfold(bq); ',loose=QB)
    A('finl',['look']+G,r,'u = look(a);','u = s == 0; fin(q);',rp+fb('q'),C('look')+'close();','step_until(call(fin, 0).entry); step(fin, { h: bq });',inv=iv(f,'s'),loose=QB)
    A('valin',['look']+G,r,'u = val(q);','u = s == 0; fin(q);',rp+fb('q'),C('val','h: bq')+'close();','step_until(call(fin, 0).entry); step(fin, { h: bq });',inv=iv(f,'s'),loose=QB)
    A('setmk',['set'],'','t = mk(); if (t) set(a, t);','','','step_until(call(set, 0).entry); ' if 0 else 'step_until(statement(4).statement(1).entry); if t == 0 { unfold(mn(t)); step_until(statement(4).statement(2).entry); } else { unfold(mn(t)); '+S_('set')+'step_until(statement(4).statement(2).entry); } close();','',mk=1,qs='')
    A('scr',G,r,'t = mk(); if (t) free(t);','u = s == 0;',rp,'step_until(statement(5).statement(1).entry); if t == 0 { unfold(mn(t)); step_until(statement(5).statement(2).entry); } else { unfold(mn(t)); step_until(statement(5).statement(2).entry); } close();','',mk=1,qs='',inv=iv(f,'s'))
    A('setb',['set']+G,r,'t = mk(); if (t) set(b, t);','u = s == 0;',rp,'step_until(statement(5).statement(1).entry); if t == 0 { unfold(mn(t)); step_until(statement(5).statement(2).entry); } else { unfold(mn(t)); '+S_('set','b')+'step_until(statement(5).statement(2).entry); } close();','',mk=1,qs='',objs='ab',inv=iv(f,'s'))
    A('swap',['swap'],'','swap(a, b);','','','step_until(call(swap, 0).entry); let { g: ha, d: hb } = step(swap, { h: ha, e: hb }); close();','',objs='ab',qs='')
    A('setpre',['set','look'],'set(a, q);','u = look(a);','u = q == 0;',S_('set'),C('look')+'close();','',inv=iv(f,'q'))
    A('getuse',['get','put'],'','put(a, 1); s = get(a); u = s == 0;','','',C('put')+C('get')+'step(); step(); close();','',qs='')
    A('setpost',['look','set'],'','u = look(a);','set(a, q); u = q == 0;','',C('look')+'close();',S_('set'),loose=QL('q'))
    A('dropb',['look','drop']+G,'s = get(a);' if 0 else r,'u = look(a);','free(q); u = s == 0;',rp,C('look')+'close();','',inv=iv(f,'s'),loose=QL('q')) if 1 else 0
    if f.opt in(1,2):
      A('rt',['take','set'],'','t = take(a); t->v = 1; set(a, t);','','',S_('take')+'step(); '+S_('set')+'close();','',qs='')
main()
