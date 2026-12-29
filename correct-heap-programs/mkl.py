import sys; from mk import MKC,MKK
import h; h.P.clear()
from lib import *; from h import *
MKQ=MKK.replace('struct n* mk()','struct n* mk()')
def f_(f,cs,name,use,before,body,after,pb,pre,pt,pa,inv='',objs='a',ext=()):
    N={0:'',1:'{0}->p != 0;',2:'',3:'{0}->k != 0;'}[f.opt]
    if f.opt==1 and cs=='f': N='h{0}.q != 0;'
    req=' '.join(f.req.replace('o !=',o+' !=')+f' owns h{o}: held({o});'+(' requires '+N if N else '').format(o) for o in objs)
    # early return may leave opt objects empty: ownership only
    linv=' '.join(f'owns h{o}: held({o}); '+('invariant '+N.format(o) if N else '') for o in objs)
    hs=[callee(f,n,cs) for n in use]+[EX[n] for n in ext]
    c=CS+MKC+'\n'+'\n'.join(x[0] for x in hs)+f'\nint f({", ".join("struct o *"+o for o in objs)}, int k) {{ int u = 0; struct n *s = 0; struct n *t = 0; int i = 0; {before} while (i < k) {{ t = mk(); if (t == 0) {{ return 1; }} {body} i = i + 1; }} {after} return u; }}'
    k=f.res+'\n'+BLK+MKK+'\n'+'\n'.join(x[1] for x in hs)+f'\nint32 f({", ".join("struct o* "+o for o in objs)}, int32 k) {{ {req} ensures 0 == 0; }} by {{ {pb} step_until(loop(0).entry); loop {{ decreases k - i; {linv} {inv} maintain by {{ {pre} step_until(call(mk, 0).entry); step(); step(); if t == 0 {{ unfold(mn(t)); step_until(function.exit); close(); }} else {{ unfold(mn(t)); {pt} close(); }} }} }} {pa} step_until(function.exit); close(); }}'
    add(f'{f.name}_{cs}_{name}',1,c,k)
C=lambda n,h='h: ha',i=0:f'step_until(call({n}, {i}).entry); step({n}, {{ {h} }}); '
S_=lambda n,o='a',i=0:f'step_until(call({n}, {i}).entry); let {{ g: h{o} }} = step({n}, {{ h: h{o} }}); '
def iv(f,cs,x,o='a'): return (f'invariant {f.ens("h"+o,x)};' if cs in 'fb' else '')+(f' invariant {o}->p == {x};' if cs in 'cb' else '')
import copy
for f in Fs.values():
  for cs in 'fcb':
    if f.opt==2: continue
    A=lambda n,*a,**k:f_(f,cs,n,*a,**k)
    r='s = a->p;'; rp='step_until(assignment(s, 1).entry); '+f.opk('ha','a',lambda s:'step(); '+f.ref('ha','a','p'))
    rl=lambda n:f'step_until(assignment(s, {n}).entry); '+f.opk('ha','a',lambda s:'step(); '+f.ref('ha','a','p'))
    I=iv(f,cs,'s')
    A('set',['set'],'','set(a, t);','','','',S_('set'),'')
    A('rset',['set'],r,'set(a, t);','',rp,'',S_('set'),'')                      # old copy taken, never used again
    A('rcset',['set'],r+' u = s == 0;','set(a, t);','',rp+'step(); step(); ','',S_('set'),'')      # used only before
    A('rgset',['set','get'],'s = get(a); u = s == 0;','set(a, t);','','step_until(call(get, 0).entry); step(get, { h: ha }); ','',S_('set'),'')
    A('setg',['set','get'],'','set(a, t); s = get(a); u = s == 0;','','','',S_('set')+C('get')+'step(); step(); ','')
    A('setr',['set'],'','set(a, t); s = a->p; u = s == 0;','','','',S_('set')+rl(1)+'step(); ','')
    A('usesett',['set'],'','set(a, t); u = t == 0;','','','',S_('set')+'step(); ','')
    A('peekset',['set','look'],'','u = look(a); set(a, t);','','','',C('look')+S_('set'),'')
    A('xchf',['xch'],'','s = xch(a, t); free(s);','','','',S_('xch')+'step(); step(); ','')
    A('xchfr',['xch'],r+' u = s == 0;','t = xch(a, t); free(t);','',rp+'step(); step(); ','',S_('xch')+'step(); step(); ','')
    A('scr',[],r,'free(t);','u = s == 0;',rp,'','step(); ','',inv=I)
    A('scrfin',[],r,'fin(t);','u = s == 0;',rp,'',fb('t')+'step_until(call(fin, 0).entry); step(fin, { h: bt }); ','',inv=I,ext=['fin'])
    A('scrtidy',[],r,'u = tidyk(a, t);' if 0 else 'fin(t); u = s == 0;','u = s == 0;',rp,'',fb('t')+'step_until(call(fin, 0).entry); step(fin, { h: bt }); step(); ','',inv=I,ext=['fin'])
    A('setb',['set'],r,'set(b, t);','u = s == 0;',rp,'',S_('set','b'),'',inv=I,objs='ab')
    A('setb2',['set','look'],r,'set(b, t); u = look(a);','u = s == 0;',rp,'',S_('set','b')+C('look'),'',inv=I,objs='ab')
    A('setab',['set','swap'],'','set(b, t); swap(a, b);','','','',S_('set','b')+'step_until(call(swap, 0).entry); let { g: ha, d: hb } = step(swap, { h: ha, e: hb }); ','',objs='ab')
    A('setdrop',['set','drop'] if 0 else ['set'],r+' u = s == 0;','set(a, t); u = t == 0;','',rp+'step(); step(); ','',S_('set')+'step(); ','')
main()
