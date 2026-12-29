import sys; from lib import *; from h import *
# two blocks in one owner
def two(cs,nst):
    IN='field q: struct n*; field r: struct n*; owns *o; '+BL('o->p')+BL('o->b')+' fact o->p == q; fact o->b == r; fact q != 0; fact r != 0;'
    if nst: res=f'resource in0(o: struct o*) {{ {IN} }}\nresource held(o: struct o*) {{ field q: struct n*; field r: struct n*; owns c: in0(o); fact c.q == q; fact c.r == r; }}'
    else: res=f'resource held(o: struct o*) {{ {IN} }}'
    U=lambda h,o:f'let {{}} = unfold({h}); ' if not nst else f'let {{ c: {h}c }} = unfold({h}); let {{}} = unfold({h}c); '
    R=lambda h,o:(f'let {h} = fold(held({o}), {{ q: {o}->p, r: {o}->b }}); ' if not nst else f'let {h}c = fold(in0({o}), {{ q: {o}->p, r: {o}->b }}); let {h} = fold(held({o}), {{ q: {o}->p, r: {o}->b, c: {h}c }}); ')
    def E(q,r): return ' '.join(([f'ensures g.q == {q[0]}; ensures g.r == {r[0]};'] if cs in 'fb' else [])+([f'ensures o->p == {q[1]}; ensures o->b == {r[1]};'] if cs in 'cb' else []))
    OQ=('old(h.q)','old(o->p)'); OR=('old(h.r)','old(o->b)'); X_='step_until(function.exit); '
    fn={'setp':('void setp(struct o *o, struct n *x) { free(o->p); o->p = x; }',f'void setp(struct o* o, struct n* x) {{ consumes h: held(o); requires x != 0; consumes *x; consumes allocation(x, 8); produces g: held(o); {E(("x","x"),OR)} }} by {{ {U("h","o")}{X_}{R("g","o")}close(); }}'),
     'setb':('void setb(struct o *o, struct n *x) { free(o->b); o->b = x; }',f'void setb(struct o* o, struct n* x) {{ consumes h: held(o); requires x != 0; consumes *x; consumes allocation(x, 8); produces g: held(o); {E(OQ,("x","x"))} }} by {{ {U("h","o")}{X_}{R("g","o")}close(); }}'),
     'flip':('void flip(struct o *o) { struct n *t = o->p; o->p = o->b; o->b = t; }',f'void flip(struct o* o) {{ consumes h: held(o); produces g: held(o); {E(OR,OQ)} }} by {{ {U("h","o")}{X_}{R("g","o")}close(); }}'),
     'look':('int look(struct o *o) { return o->k; }',f'int32 look(struct o* o) {{ consumes h: held(o); produces g: held(o); {E(OQ,OR)} }} by {{ {U("h","o")}{X_}{R("g","o")}close(); }}'),
     'drop':('void drop(struct o *o) { free(o->p); free(o->b); }',f'void drop(struct o* o) {{ consumes h: held(o); produces *o; }} by {{ {U("h","o")}{X_}close(); }}')}
    return res,fn,U,R
CX=lambda n,a='h',i=0:f'step_until(call({n}, {i}).entry); let {{ g: h }} = step({n}, {{ h: h }}); '
DROP='step_until(call(drop, 0).entry); step(drop, { h: h }); '
for nst in 0,1:
  for cs in 'fcb':
    res,fn,U,R=two(cs,nst)
    RS='let_'; op=U('h','a')+'step(); step(); '+R('h','a')       # struct n *s = a->x;
    def T(n,body,pf,dr=0):
        us=[x for x in fn if x+'(' in body]
        add(f'two{nst}_{cs}_{n}',1,CS+'\n'.join(fn[x][0] for x in us)+f'\nint f(struct o *a, struct n *q, struct n *r, int k) {{ {body} }}',res+'\n'+'\n'.join(fn[x][1] for x in us)+f'\nint32 f(struct o* a, struct n* q, struct n* r, int32 k) {{ {"consumes h: held(a); produces *a;" if dr else "owns h: held(a);"} requires q != 0; consumes *q; consumes allocation(q, 8); requires r != 0; consumes *r; consumes allocation(r, 8); ensures 0 == 0; }} by {{ {pf} step_until(function.exit); close(); }}')
    T('keepp','struct n *s = a->p; setb(a, q); int u = s == 0; free(r); return u;',op+CX('setb'))
    T('keepb','struct n *s = a->b; setp(a, q); int u = s == 0; free(r); return u;',op+CX('setp'))
    T('keepp2','struct n *s = a->p; setb(a, q); setb(a, r); return s == 0;',op+CX('setb')+CX('setb','h',1))
    T('flip','struct n *s = a->p; flip(a); int u = s == 0; free(q); free(r); return u;',op+CX('flip'))
    T('flipset','struct n *s = a->p; flip(a); setp(a, q); int u = s == 0; free(r); return u;',op+CX('flip')+CX('setp'))
    T('setflip','struct n *s = a->p; setb(a, q); flip(a); setb(a, r); return q == 0;',op+CX('setb')+CX('flip')+CX('setb','h',1))
    T('look','struct n *s = a->p; int u = look(a); u = s == 0; free(q); free(r); return u;',op+CX('look'))
    T('sets','setp(a, q); setb(a, r); return (q == 0) + (r == 0);',CX('setp')+CX('setb'))
    T('setsd','setp(a, q); setb(a, r); int u = (q == 0) + (r == 0); drop(a); return u;',CX('setp')+CX('setb')+DROP,1)
    T('lp',' struct n *s = a->p; setb(a, q); int i = 0; while (i < k) { flip(a); flip(a); i = i + 1; } free(r); return s == 0;',op+CX('setb')+f'step_until(loop(0).entry); loop {{ decreases k - i; owns h: held(a); {"invariant h.q == s;" if cs in "fb" else ""} {"invariant a->p == s;" if cs in "cb" else ""} maintain by {{ {CX("flip")}{CX("flip","h",1)}close(); }} }} ')
# growable buffer
CB='#include <stdlib.h>\nstruct buf { int *d; int cap; int len; };\n'
def B(cs,sz):
    al={'mul':'allocation(b->d, b->cap * 4)','u64':'allocation(b->d, (b->cap as uint64) * 4u64)'}[sz]; na=al.replace('b->d','x').replace("b->cap","n")
    res=f'resource buf(b: struct buf*) {{ field d: int32*; field cap: int32; field len: int32; owns *b; owns b->d[0..b->cap]; owns {al}; fact b->d == d; fact b->cap == cap; fact b->len == len; fact d != 0; fact 0 <= len; fact len <= cap; fact 0 < cap; fact cap < 1000; }}'
    U='let {} = unfold(h); '; R=lambda h,o='b':f'let {h} = fold(buf({o}), {{ d: {o}->d, cap: {o}->cap, len: {o}->len }}); '
    def E(d,cap,ln,g='g'): return ' '.join(([f'ensures {g}.d == {d[0]}; ensures {g}.cap == {cap[0]}; ensures {g}.len == {ln[0]};'] if cs in 'fb' else [])+([f'ensures b->d == {d[1]}; ensures b->cap == {cap[1]}; ensures b->len == {ln[1]};'] if cs in 'cb' else []))
    OD=('old(h.d)','old(b->d)');OC=('old(h.cap)','old(b->cap)');OL=('old(h.len)','old(b->len)'); X_='step_until(function.exit); '
    rq='requires h.len < h.cap;' if cs!='c' else 'requires b->len < b->cap;'
    fn={'push':('void push(struct buf *b, int v) { b->d[b->len] = v; b->len = b->len + 1; }',f'void push(struct buf* b, int32 v) {{ consumes h: buf(b); {rq} produces g: buf(b); {E(OD,OC,(OL[0]+" + 1",OL[1]+" + 1"))} }} by {{ {U}{X_}{R("g")}close(); }}'),
     'clear':('void clear(struct buf *b) { b->len = 0; }',f'void clear(struct buf* b) {{ consumes h: buf(b); produces g: buf(b); {E(OD,OC,("0","0"))} }} by {{ {U}{X_}{R("g")}close(); }}'),
     'size':('int size(struct buf *b) { return b->len; }',f'int32 size(struct buf* b) {{ consumes h: buf(b); produces g: buf(b); {E(OD,OC,OL)} }} by {{ {U}{X_}{R("g")}close(); }}'),
     'renew':('void renew(struct buf *b, int *x, int n) { free(b->d); b->d = x; b->cap = n; b->len = 0; }',f'void renew(struct buf* b, int32* x, int32 n) {{ consumes h: buf(b); requires x != 0; requires 0 < n; requires n < 1000; consumes x[0..n]; consumes {na}; produces g: buf(b); {E(("x","x"),("n","n"),("0","0"))} }} by {{ {U}{X_}{R("g")}close(); }}'),
     'done':('void done(struct buf *b) { free(b->d); }',f'void done(struct buf* b) {{ consumes h: buf(b); produces *b; }} by {{ {U}{X_}close(); }}')}
    C1=lambda n,h='h',i=0:f'step_until(call({n}, {i}).entry); let {{ g: {h} }} = step({n}, {{ h: {h} }}); '
    rd=lambda h,o:U.replace('(h)',f'({h})')+'step(); step(); '+R(h,o)
    def T(n,body,pf,dr='',tb=0):
        us=[x for x in fn if x+'(' in body]
        own=lambda h,o:(f'consumes {h}: buf({o}); produces *{o};' if o in dr else f'owns {h}: buf({o});')
        add(f'buf{sz}_{cs}_{n}',1,CB+'\n'.join(fn[x][0] for x in us)+f'\nint f(struct buf *a, {"struct buf *c, " if tb else ""}int *x, int n, int k) {{ {body} }}',res+'\n'+'\n'.join(fn[x][1] for x in us)+f'\nint32 f(struct buf* a, {"struct buf* c, " if tb else ""}int32* x, int32 n, int32 k) {{ {own("h","a")} {own("e","c") if tb else ""} requires x != 0; requires 2 < n; requires n < 1000; consumes x[0..n]; consumes {na}; ensures 0 == 0; }} by {{ {pf} step_until(function.exit); close(); }}')
    T('renew','renew(a, x, n); return x == 0;',C1('renew'))
    T('renewpush','renew(a, x, n); push(a, 1); push(a, 2); return x == 0;',C1('renew')+C1('push')+C1('push','h',1))
    T('keepd','int *s = a->d; int u = size(a); clear(a); u = s == 0; free(x); return u;',rd('h','a')+C1('size')+C1('clear'))
    T('other','int *s = a->d; renew(c, x, n); return s == 0;',rd('h','a')+C1('renew','e'),tb=1)
    T('other2','int *s = a->d; renew(c, x, n); push(c, 1); int u = size(a); u = s == 0; return u;',rd('h','a')+C1('renew','e')+C1('push','e')+C1('size'),tb=1)
    T('otherdone','int *s = a->d; done(c); int u = s == 0; free(x); return u;',rd('h','a')+'step_until(call(done, 0).entry); step(done, { h: e }); ',dr='c',tb=1)
    T('done','renew(a, x, n); push(a, 1); int u = x == 0; done(a); return u;',C1('renew')+C1('push')+'step_until(call(done, 0).entry); step(done, { h: h }); ',dr='a')
    iv=(f'invariant h.d == s; invariant h.len == 0;' if cs in 'fb' else '')+(f'invariant a->d == s; invariant a->len == 0;' if cs in 'cb' else '')
    T('lpclear','int *s = a->d; clear(a); int i = 0; while (i < k) { clear(a); i = i + 1; } free(x); return s == 0;',rd('h','a')+C1('clear')+f'step_until(loop(0).entry); loop {{ decreases k - i; owns h: buf(a); {iv} maintain by {{ {C1("clear","h",1)}close(); }} }} ')
    T('lppush','renew(a, x, n); int i = 0; while (i < n) { push(a, i); i = i + 1; } return x == 0;',C1('renew')+'step_until(loop(0).entry); loop { decreases n - i; owns h: buf(a); invariant 0 <= i; invariant i <= n; '+(iv.replace('== s','== x').replace('len == 0','len == i'))+(' invariant h.cap == n;' if cs in 'fb' else '')+(' invariant a->cap == n;' if cs in 'cb' else '')+' maintain by { '+C1('push')+'close(); } } ')
for cs in 'fcb':
  for sz in ('mul','u64'): B(cs,sz)
main()
