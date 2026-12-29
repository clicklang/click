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
      LV=o(0)
      t('z1','q->v = 3; fin(q); t = a->p; free(r);',[],['fin'],FIN+AS+o())
      t('z2','*z = 3; fin(q); t = a->p; free(r);',[],['fin'],FIN+AS+o())
      t('z3','q->v = 3; u = tidy(z, q); t = a->p; free(r);',[],['tidy'],TD+AS+o())
      t('z4','q->v = 3; fin(q); t = a->p; u = t == 0; free(r);',[],['fin'],FIN+AS+o())
      t('z5','q->v = 3; t = a->p; fin(q); free(r);',[],['fin'],AS+o()+FIN)
      t('z6','q->v = 3; free(q); t = a->p; free(r);',[],[],AS+o())
      t('z7','r->v = 3; fin(q); t = a->p; free(r);',[],['fin'],FIN+AS+o())
      t('z8','q->v = 3; fin(q); u = look(a); free(r);',['look'],['fin'],FIN)
      t('z9','q->v = 3; fin(q); put(a, 7); free(r);',['put'],['fin'],FIN)
      t('z9s','q->v = 3; fin(q); set(a, r);',['set'],['fin'],FIN+S_('set'))
      t('w1','q->v = 3; fin(q); put(a, 7); free(r);',['put'],['fin'],'step_until(call(fin, 0).entry); '+LV+FIN)
      t('w2','q->v = 3; fin(q); put(a, 7); free(r);',['put'],['fin'],LV+FIN)
      t('w3','q->v = 3; fin(q); put(a, 7); free(r);',['put'],['fin'],FIN,req2='requires separate(memory(*a), memory(*q));')
      t('w4','q->v = 3; fin(q); put(a, 7); free(r);',['put'],['fin'],'step_until(call(fin, 0).entry); let bq = fold(bk(q), { v: q->v }); let {} = unfold(bq); '+FIN)
      t('w5','q->v = 3; fin(q); put(a, 7); free(r);',['put'],['fin'],FIN,req2='requires ha.q != 0;')
main()
