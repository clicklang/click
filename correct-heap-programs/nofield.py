import sys; from lib import *; from h import *
# the same owners with no field: held(o) is unnamed, contracts can name only the cell
RS={'flat':(f'resource held(o: struct o*) {{ owns *o; {BL("o->p")} fact o->p != 0; }}','unfold(held({0})); ','fold(held({0})); '),
    'opt':(MB+'resource held(o: struct o*) { owns *o; owns mb(o->p); }','unfold(held({0})); unfold(mb({0}->p)); ','fold(mb({0}->p)); fold(held({0})); ')}
BK=f'resource bk(x: struct n*) {{ {BL("x")} fact x != 0; }}\n'
X_='step_until(function.exit); '
for fn,(res,U,R) in RS.items():
  for cell in (0,1):
    u,r=U.format('o'),R.format('o'); ua,ra=U.format('a'),R.format('a')
    nn='requires o->p != 0; ' if fn=='opt' else ''; na='requires a->p != 0; ' if fn=='opt' else ''
    E='ensures o->p == q; ' if cell else ''; K='ensures o->p == old(o->p); ' if cell else ''
    H={'xch':('struct n *xch(struct o *o, struct n *q) { struct n *r = o->p; o->p = q; return r; }',f'struct n* xch(struct o* o, struct n* q) {{ owns held(o); {nn}{Q} {E}ensures result == old(o->p); ensures result != 0; ensures aligned(result, 4); produces *result; produces allocation(result, 8); }} by {{ {u}{X_}{r}close(); }}'),
       'put':('void put(struct o *o, int x) { o->p->v = x; }',f'void put(struct o* o, int32 x) {{ owns held(o); {nn}{K} }} by {{ {u}{X_}{r}close(); }}'),
       'fin':('void fin(struct n *x) { free(x); }','void fin(struct n* x) { consumes bk(x); } by { unfold(bk(x)); step_until(function.exit); close(); }')}
    def T(n,body,use,pf):
        c=CS+'\n'.join(H[x][0] for x in use)+f'\nint f(struct o *a, struct n *q, struct n *r) {{ int u = 0; struct n *s = 0; struct n *t = 0; {body} return u; }}'
        k=res+'\n'+BK+'\n'.join(H[x][1] for x in use)+f'\nint32 f(struct o* a, struct n* q, struct n* r) {{ owns held(a); {na}requires q != 0; consumes *q; consumes allocation(q, 8); requires r != 0; consumes *r; consumes allocation(r, 8); ensures 0 == 0; }} by {{ {pf}step_until(function.exit); close(); }}'
        add(f'nfd_{fn}_{"cell" if cell else "none"}_{n}',1,c,k)
    G='step_until(assignment(t, 1).entry); '+ua+'step(); '+ra
    if False: G='step_until(assignment(t, 1).entry); unfold(held(a)); step(); fold(held(a)); '
    XC='step_until(call(xch, 0).entry); step(); '; FI='step_until(call(fin, 0).entry); fold(bk(q)); step(); '
    T('A1','s = xch(a, q); t = a->p; u = t == 0; free(s); free(r);',['xch'],XC+G)
    T('A4','s = xch(a, q); free(s); t = a->p; u = t == 0; free(r);',['xch'],XC+G)
    T('A7','s = xch(a, q); u = q == 0; free(s); free(r);',['xch'],XC)
    T('B1','q->v = 3; fin(q); t = a->p; free(r);',['fin'],FI+G)
    T('B4','q->v = 3; fin(q); t = a->p; u = t == 0; free(r);',['fin'],FI+G)
    T('B9','q->v = 3; fin(q); put(a, 7); free(r);',['fin','put'],FI)
    T('B9n','fin(q); put(a, 7); free(r);',['fin','put'],FI)
    T('B9w','q->v = 3; fin(q); put(a, 7); free(r);',['fin','put'],'step_until(call(fin, 0).entry); '+ua+ra+FI)
main()
