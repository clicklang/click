import sys; from lib import *; from h import *
S_=lambda n,o='a',i=0:f'step_until(call({n}, {i}).entry); let {{ g: h{o} }} = step({n}, {{ h: h{o} }}); '
def T(f,cs,n,body,use,ex,pf,req2=''):
    N={0:'',1:'a->p != 0;',2:'a->p != 0;',3:'a->k != 0;'}[f.opt]
    if f.opt==1 and cs=='f': N='ha.q != 0;'
    hs=[callee(f,x,cs) for x in use]+[EX[x] for x in ex]
    c=CS+'\n'.join(x[0] for x in hs)+f'\nint f(struct o *a, struct n *q, struct n *r, int *z) {{ int u = 0; struct n *s = 0; struct n *t = 0; {body} return u; }}'
    k=f.res+'\n'+BLK+'\n'.join(x[1] for x in hs)+f'\nint32 f(struct o* a, struct n* q, struct n* r, int32* z) {{ {f.req.replace("o !=","a !=")} owns ha: held(a); {"requires "+N if N else ""} {req2} requires q != 0; consumes *q; consumes allocation(q, 8); requires r != 0; consumes *r; consumes allocation(r, 8); owns *z; ensures 0 == 0; }} by {{ {pf} step_until(function.exit); close(); }}'
    add(f'{f.name}_{cs}_{n}',1,c,k)
for f in Fs.values():
  for cs in 'fcb':
    if f.opt==2: continue
    o=lambda k=1:f.opk('ha','a',lambda s:('step(); ' if k else '')+f.ref('ha','a','p')+' ')
    t=lambda *a,**k:T(f,cs,*a,**k)
    FIN='step_until(call(fin, 0).entry); '+fb('q')+'step(fin, { h: bq }); '; TD=FIN.replace('fin','tidy')
    AS='step_until(assignment(t, 1).entry); '
    # X: q goes in, the old block comes out, then the cell is read and compared
    if 1:
      t('x1','s = xch(a, q); t = a->p; u = t == 0; free(s); free(r);',['xch'],[],S_('xch')+AS+o())
      t('x2','put(a, 7); s = xch(a, q); t = a->p; u = t == 0; free(s); free(r);',['put','xch'],[],'step_until(call(put, 0).entry); step(put, { h: ha }); '+S_('xch')+AS+o())
      t('x3','s = xch(a, q); t = a->p; free(s); u = t == 0; free(r);',['xch'],[],S_('xch')+AS+o())
      t('x4','s = xch(a, q); free(s); t = a->p; u = t == 0; free(r);',['xch'],[],S_('xch')+AS+o())
      t('x5','set(a, q); t = a->p; u = t == 0; free(r);',['set'],[],S_('set')+AS+o())
      t('x6','put(a, 7); set(a, q); t = a->p; u = t == 0; free(r);',['put','set'],[],'step_until(call(put, 0).entry); step(put, { h: ha }); '+S_('set')+AS+o())
      t('x7','s = xch(a, q); u = q == 0; t = a->p; u = t == 0; free(s); free(r);',['xch'],[],S_('xch')+AS+o())
      # Y: an unrelated block is freed while a stays folded; then a is read
      t('y1','fin(q); t = a->p; free(r);',[],['fin'],FIN+AS+o())
      t('y2','u = tidy(z, q); t = a->p; free(r);',[],['tidy'],TD+AS+o())
      t('y3','free(q); t = a->p; free(r);',[],[],AS+o())
      t('y4','fin(q); t = a->p; u = t == 0; free(r);',[],['fin'],FIN+AS+o())
      t('y5','fin(q); u = a->p->v; free(r);',[],['fin'],FIN+AS.replace('(t','(u')+o())
      t('y1w','fin(q); t = a->p; free(r);',[],['fin'],o(0)+FIN+AS+o())       # opened and closed first
      t('y1f','fin(q); t = a->p; free(r);',[],['fin'],FIN+AS+o(),req2='requires ha.q != 0;')
      t('y1s','fin(q); t = a->p; free(r);',[],['fin'],FIN+AS+o(),req2='requires separate(memory(*a), memory(*q));')
main()
